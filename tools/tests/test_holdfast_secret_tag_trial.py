# SPDX-License-Identifier: Apache-2.0
"""Tests for Q25ek constant-time authentication-tag verification, zeroization, Rocq laws, and controls."""

from __future__ import annotations

from dataclasses import replace
from pathlib import Path
from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import (
    elaborate,
    first_slice,
    gallina_module_name,
    parser,
    rocq_cache,
    secret_tag_trial,
    solver_ledger,
    sync_lowering,
)

INDEPENDENT_CASES = True
ROOT = TOOLS.parent
VERIFIEDOS_CCOMP = first_slice.default_verifiedos_ccomp() or first_slice.QUALIFIED_Q39_CCOMP


def _host_assets_profiles_and_ifc_policy() -> None:
    hf_path = ROOT / secret_tag_trial.TAG_VERIFY_EXAMPLE
    laws_path = ROOT / secret_tag_trial.SECRET_TAG_VERIFY_V
    ensure(hf_path.is_file(), f"missing {hf_path}")
    ensure(laws_path.is_file(), f"missing {laws_path}")

    laws_text = laws_path.read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(laws_text)
    ensure(not solver_ledger.ledger(laws_text), "secret_tag_verify.v must declare zero axioms")
    ensure(len(secret_tag_trial.SECRET_TAG_THEOREMS) == 7, "expected 7 Rocq theorems in SecretTagVerify")

    ifc_report = secret_tag_trial._run_ifc_policy_checks()
    pos = cast("dict[str, object]", ifc_report["positive"])
    ensure(pos["accepted"] is True and pos["constant_time"] is True, f"positive IFC check failed: {pos}")
    ensure(
        pos["declassifications"] == ["verdict:tag_equality_verdict"],
        f"unexpected declassification policy: {pos}",
    )

    neg3 = cast("dict[str, object]", ifc_report["policy_undeclared_declassification_refused"])
    ensure(neg3["caught"] is True, f"negative control 3 not caught: {neg3}")
    ensure(neg3["undeclared_policy_accepted"] is False, f"undeclared policy was accepted: {neg3}")
    ensure(neg3["direct_leak_accepted"] is False, f"direct secret leak was accepted: {neg3}")
    ensure(
        "ifc-unauthorized-declassify" in cast("list[str]", neg3["undeclared_policy_diagnostics"]),
        f"missing ifc-unauthorized-declassify diagnostic: {neg3}",
    )
    ensure(
        "ifc-secret-to-public-flow" in cast("list[str]", neg3["direct_leak_diagnostics"]),
        f"missing ifc-secret-to-public-flow diagnostic: {neg3}",
    )

    with raises(ValueError):
        secret_tag_trial._resolve_ccomp(Path("/nonexistent/holdfast-missing-ccomp"))
    with raises(ValueError):
        secret_tag_trial._build_c_oracle_source("/* empty */", mode="unsupported")


def _tag_verify_hf_elaborate_lower_and_rocqchk() -> None:
    hf_bytes = (ROOT / secret_tag_trial.TAG_VERIFY_EXAMPLE).read_bytes()
    with parser.cached_build(ROOT) as compiled:
        parsed = parser.parse_source(compiled, hf_bytes, surface=True)
    checked = elaborate.elaborate(hf_bytes, parsed)
    solver_ledger.check_kernel_profile(checked.gallina)
    ensure(not solver_ledger.ledger(checked.gallina), "examples/tag_verify.hf must have zero solver axioms")

    rocq_mod = gallina_module_name(checked.module)
    exports = solver_ledger.math_exports(checked.gallina)
    axioms, _, _ = rocq_cache.verify_gallina_units(
        [("TagVerify.v", checked.gallina.encode("utf-8"))],
        audit_imports=("TagVerify",),
        theorem_refs=[f"{rocq_mod}.{exp}" for exp in exports],
        module_name=rocq_mod,
        audit_filename="AuditTagVerify.v",
        prefix="holdfast-tag-verify-test-",
    )
    ensure(not axioms, f"rocqchk reported axioms on examples/tag_verify.hf: {axioms}")

    lowered = sync_lowering.lower_module(hf_bytes, parsed, checked=checked)
    audit = secret_tag_trial._audit_ct_lowering(lowered)
    ensure(audit["no_early_return_in_verify_loop"] is True, f"unexpected loop audit: {audit}")
    ensure(audit["no_branch_in_verify_loop"] is True, f"unexpected loop audit: {audit}")

    # Inject a synthetic early return into the VerifyTag loop to verify the static gate refuses it.
    loop_range = cast("list[int]", audit["verify_loop_c_lines"])
    c_lines = lowered.c_source.splitlines()
    c_lines[loop_range[0]] = "        if (diff != 0U) { return 0; }"
    tampered = replace(lowered, c_source="\n".join(c_lines) + "\n")
    with raises(ValueError):
        secret_tag_trial._audit_ct_lowering(tampered)


def _rocq_secret_tag_verify_zero_axioms() -> None:
    laws_bytes = (ROOT / secret_tag_trial.SECRET_TAG_VERIFY_V).read_bytes()
    reported_axioms, _, _ = rocq_cache.verify_gallina_units(
        [("secret_tag_verify.v", laws_bytes)],
        audit_imports=("secret_tag_verify",),
        theorem_refs=[f"SecretTagVerify.{name}" for name in secret_tag_trial.SECRET_TAG_THEOREMS],
        module_name="SecretTagVerify",
        audit_filename="AuditSecretTagVerify.v",
        prefix="holdfast-secret-tag-laws-test-",
    )
    ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _c11_oracle_functional_traces_zeroize_and_negative_controls() -> None:
    hf_bytes = (ROOT / secret_tag_trial.TAG_VERIFY_EXAMPLE).read_bytes()
    with parser.cached_build(ROOT) as compiled:
        parsed = parser.parse_source(compiled, hf_bytes, surface=True)
    checked = elaborate.elaborate(hf_bytes, parsed)
    lowered = sync_lowering.lower_module(hf_bytes, parsed, checked=checked)

    pos = secret_tag_trial._run_c11_oracle(lowered, mode="positive", expected_exit=0)
    summary = secret_tag_trial._verify_positive_traces(pos)
    ensure(summary["o0_o2_traces_identical"] is True, f"-O0/-O2 traces diverged: {summary}")
    ensure(summary["verify_trace_events"] == 32, f"unexpected VerifyTag event count: {summary}")
    ensure(summary["zeroize_trace_events"] == 16, f"unexpected ZeroizeTag event count: {summary}")

    early = secret_tag_trial._run_c11_oracle(
        lowered,
        mode="early_exit",
        expected_exit=secret_tag_trial._EXIT_EARLY_EXIT_CAUGHT,
    )
    early_opts = cast("dict[str, dict[str, object]]", early["optimizations"])
    for opt in ("-O0", "-O2"):
        cases_map = cast("dict[str, dict[str, object]]", early_opts[opt]["cases"])
        ensure(cases_map["early_equal"]["verdict"] == 1, f"early_equal wrong at {opt}")
        ensure(cases_map["early_first_mismatch"]["verdict"] == 0, f"early_first wrong at {opt}")
        ensure(cases_map["early_middle_mismatch"]["verdict"] == 0, f"early_middle wrong at {opt}")
        ensure(cases_map["early_last_mismatch"]["verdict"] == 0, f"early_last wrong at {opt}")
        ensure(cases_map["early_first_mismatch"]["count"] == 2, f"expected early exit at 2 reads: {cases_map}")
        ensure(cases_map["early_last_mismatch"]["count"] == 32, f"expected full 32 reads on last mismatch: {cases_map}")

    secret_tag_trial._run_c11_oracle(
        lowered,
        mode="incomplete_zeroize",
        expected_exit=secret_tag_trial._EXIT_INCOMPLETE_ZEROIZE_CAUGHT,
    )


def _full_qualify_secret_tag_and_compcert() -> None:
    ccomp_arg = VERIFIEDOS_CCOMP if VERIFIEDOS_CCOMP.is_file() else None
    report = secret_tag_trial.qualify_secret_tag(ROOT, ccomp_path=ccomp_arg, replay_rocq=True)

    ensure(report["schema"] == 1 and report["item"] == "Q25ek" and report["accepted"] is True, f"bad report: {report}")
    ensure(report["production_admission"] is False, f"production_admission must stay False: {report}")
    ensure(report["target_leakage_closed"] is False, f"target_leakage_closed must stay False: {report}")

    gaps = cast("dict[str, str]", report["open_target_gaps"])
    ensure("microarchitectural_speculative_leakage" in gaps, f"missing speculative gap note: {gaps}")
    ensure("exact_image_tal" in gaps and "Q25aq" in gaps["exact_image_tal"], f"missing Q25aq gap note: {gaps}")

    rocq_laws = cast("dict[str, object]", report["rocq_laws"])
    ensure(rocq_laws["replayed"] is True and rocq_laws["axioms"] == [], f"Rocq laws failed: {rocq_laws}")
    ensure(rocq_laws["theorem_count"] == 7, f"expected 7 theorems: {rocq_laws}")

    source_ex = cast("dict[str, object]", report["source_example"])
    ensure(source_ex["solver_ledger"] == [] and source_ex["rocq_axioms"] == [], f"source axioms: {source_ex}")

    c_oracle = cast("dict[str, object]", report["c_oracle"])
    ensure(c_oracle["trace_equivalence_verified"] is True, f"trace equivalence missing: {c_oracle}")
    ensure(c_oracle["zeroization_verified"] is True, f"zeroization check missing: {c_oracle}")

    compcert = cast("dict[str, object]", c_oracle["compcert"])
    if ccomp_arg is not None:
        ensure(compcert["available"] is True, f"expected CompCert available: {compcert}")
        ensure(compcert["compile_exit_code"] == 0, f"CompCert compile failed: {compcert}")
        ensure(cast("int", compcert["assembly_line_count"]) > 100, f"unexpected asm lines: {compcert}")
        ensure(compcert["interp_positive_exit_code"] == 0, f"CompCert interp failed: {compcert}")
        ensure(
            compcert["interp_early_exit_control_code"] == secret_tag_trial._EXIT_EARLY_EXIT_CAUGHT,
            f"CompCert early-exit control mismatch: {compcert}",
        )
        ensure(
            compcert["interp_incomplete_zeroize_control_code"] == secret_tag_trial._EXIT_INCOMPLETE_ZEROIZE_CAUGHT,
            f"CompCert incomplete-zeroize control mismatch: {compcert}",
        )

    neg = cast("dict[str, dict[str, object]]", report["negative_controls"])
    for key in (
        "early_exit_comparator_refused",
        "incomplete_zeroization_refused",
        "policy_undeclared_declassification_refused",
    ):
        ensure(key in neg and neg[key]["caught"] is True, f"negative control {key!r} failed: {neg}")


def cases() -> list[Case]:
    return [
        Case(
            "Q25ek secret-tag assets, kernel profile, and IFC declassification policy controls",
            _host_assets_profiles_and_ifc_policy,
        ),
        Case(
            "Q25ek examples/tag_verify.hf elaboration, zero-axiom rocqchk, and CT C11 lowering",
            _tag_verify_hf_elaborate_lower_and_rocqchk,
            lane="toolchain",
        ),
        Case(
            "Q25ek SecretTagVerify 7 Rocq 9.3.0 theorems under Print Assumptions and rocqchk",
            _rocq_secret_tag_verify_zero_axioms,
            lane="toolchain",
        ),
        Case(
            "Q25ek C11 -O0/-O2 functional verdicts, trace equivalence, zeroization, and negative controls",
            _c11_oracle_functional_traces_zeroize_and_negative_controls,
            lane="toolchain",
        ),
        Case(
            "Q25ek full qualify_secret_tag report and VerifiedOS CompCert 3.17 oracle",
            _full_qualify_secret_tag_and_compcert,
            lane="toolchain",
        ),
    ]
