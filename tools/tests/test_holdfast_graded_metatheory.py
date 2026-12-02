# SPDX-License-Identifier: Apache-2.0
"""Audit mechanized GrTT metatheory, symbolic semiring polymorphism, and erasure proofs."""

import contextlib
import json
import os
import tempfile
import time
from collections.abc import Callable, Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
from functools import cache, partial
from pathlib import Path
from typing import cast

from tests.harness import TOOLS, Case, ensure
from tests.test_holdfast_graded import _closed_assumption_script, _replay, _source_command
from toolchain import proofenv, rocq_cache, solver_ledger
from toolchain.elaborate_types import _PRELUDE

INDEPENDENT_CASES = True

_METATHEORY_PROOFS = (
    "derives_allows_mono",
    "context_equiv_derives",
    "exchange_derives",
    "weakening_index",
    "weakening_type",
    "weakening_universe",
    "weakening_derives",
    "value_substitution_derives",
    "type_substitution_derives",
)
_GRTT_CORE_PROOFS = (
    "grtt_infer_with_sound",
    "grtt_pure_dependent_id",
    "grtt_sigma_asymmetric_box",
    "grtt_sum_exact_vs_bound",
)
_SEMIRING_PROOFS = (
    "normalize_grade_sound",
    "grade_eqb_sound",
    "grade_leb_sound",
    "semiring_laws_universal",
    "semiring_axioms_concrete",
    "poly_infer_sound",
    "poly_derives_all_valuations",
    "poly_duplicate_verified",
    "poly_split_verified",
    "poly_extract_verified",
    "poly_discard_verified",
    "poly_negative_controls",
)
_COMBINATOR_KERNEL_PROOFS = (
    "cty_eqb_sound",
    "cbranch_join_sound",
    "cinfer_sound",
    "affine_leb_sound",
    "presence_grade_leb_sound",
    "presence_contraction_sound",
    "mode_crosses_eval_cty",
    "mode_crosses_cty_eq",
    "mode_cross_check_sound",
    "mode_cross_prod_elim",
    "mode_cross_sum_elim",
    "mode_cross_arr_false",
    "mode_cross_authority_refused",
)
_ERASURE_PROOFS = (
    "eval_dty_canonical",
    "eval_dty_subst_type_var",
    "erasure_simulation",
    "closed_erasure_sound",
    "zero_computation_irrelevance",
    "zero_var_non_interference",
    "apply_nat_skip_agrees",
    "apply_type_skip_agrees",
    "let_nat_skip_agrees",
    "erasure_unused_nat_example",
    "erasure_polymorphic_identity_example",
)
_GRADED_CORE_PROOFS = (
    "cidx_eqb_sound",
    "cty_alpha_eqb_sound",
    "vec_allowsb_spec",
    "cidx_demand_sound",
    "ctype_demand_sound",
    "cuniverse_level_sound",
    "check_cenv_sound",
    "subtyb_sound",
    "fix_recurrence_okb_sound",
    "check_record_allows_sound",
    "extend_record_env_sound",
    "core_infer_sound",
)
_GRADED_CORE_METATHEORY_PROOFS = (
    "core_derives_lengths",
    "core_weakening",
    "core_weakening_erasure",
    "core_exchange",
    "core_derives_cenv_rel",
    "core_derives_nat_safe",
    "core_value_substitution",
    "core_subgrade_admissible",
    "core_grade_substitution",
    "core_zero_type_use_irrelevance",
)
_GRADED_CORE_TYPE_SUBST_PROOFS = (
    "core_type_substitution",
)
_GRADED_CORE_ERASURE_PROOFS = (
    "core_erasure_simulation",
    "core_closed_erasure_sound",
    "core_source_open_erasure_sound",
    "core_source_open_sub_erasure_sound",
    "core_source_erasure_sound",
    "core_source_sub_erasure_sound",
    "core_zero_var_non_interference",
    "core_cbv_erasure_sound",
    "core_source_cbv_erasure_sound",
    "core_source_sub_cbv_erasure_sound",
    "erased_core_cbv_observations_agree",
    "core_skip_subst_agrees",
)
_GRADED_CORE_ERASURE_DEPENDENCIES = (
    "graded_pure", "graded_domains", "graded_core", "graded_core_source",
    "graded_core_meta_base", "graded_core_meta_subst_helpers", "graded_core_meta_irrelevance",
)
_SPAN_DEPENDENCIES = (*_GRADED_CORE_ERASURE_DEPENDENCIES, "graded_core_erasure", "graded_cbv", "graded_cbv_span")
_ALL_TRACKED_GRADED_UNITS = (
    "graded_pure",
    "graded_domains",
    "graded_domain_exprs",
    "graded_cbv",
    "graded_type_irrelevance",
    "graded_erasure",
    "graded_metatheory",
    "graded_semiring",
    "graded_core",
    "graded_core_source",
    "graded_core_meta_base",
    "graded_core_meta_subst_helpers",
    "graded_core_meta_value_subst",
    "graded_core_meta_transport",
    "graded_core_meta_irrelevance",
    "graded_core_metatheory",
    "graded_core_type_subst",
    "graded_core_erasure",
    "graded_cbv_span",
    "graded_core_cbv_span",
)


def _replay_grtt_core(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    _replay(
        "graded_metatheory",
        "GradedMetatheory.GrttCore",
        _GRTT_CORE_PROOFS,
        ("graded_pure", "graded_domains"),
        batch=batch,
    )


def _replay_graded_core_metatheory(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    compile_unit = [*proofenv.rocq_command(), "-q"]
    deps = (
        "graded_pure",
        "graded_domains",
        "graded_core",
        "graded_core_meta_base",
        "graded_core_meta_subst_helpers",
        "graded_core_meta_value_subst",
        "graded_core_meta_transport",
        "graded_core_meta_irrelevance",
        "graded_core_metatheory",
    )
    with contextlib.ExitStack() as stack:
        directory = Path(stack.enter_context(tempfile.TemporaryDirectory(prefix="holdfast-graded-"))) if batch is None else batch.work_dir
        units = [(f"{name}.v", (TOOLS / "rocq" / f"{name}.v").read_bytes()) for name in deps]
        rocq_cache.materialize_units(directory, units, compiler=compile_unit)
        audit_stem = batch.unique_stem("GradeAudit_graded_core_metatheory") if batch is not None else "GradeAudit"
        audit = directory / f"{audit_stem}.v"
        audit.write_text(
            "Require Import graded_core_metatheory.\n"
            "Import GradedCoreMetatheory.\n"
            + _closed_assumption_script(_GRADED_CORE_METATHEORY_PROOFS),
            encoding="utf-8",
        )
        report = rocq_cache.compile_cached_unit(directory, audit.name, compiler=compile_unit, timeout=180)
        ensure(report.returncode == 0, report.stderr)
        solver_ledger.audit(report.stdout, 1, "GradedCoreMetatheory", ())
        if batch is not None:
            batch.register("graded_core_metatheory")
        else:
            rocq_cache.check_kernel(directory, ["graded_core_metatheory"])


def _compile_and_audit_one(proof: Path, compiler: list[str], reports: Sequence[str]) -> str:
    replay = rocq_cache.compile_cached_unit(
        proof.parent,
        proof.name,
        compiler=compiler,
        timeout=60,
        redirect_outputs=reports,
    )
    ensure(replay.returncode == 0, replay.stderr)
    for report in reports:
        solver_ledger.audit(proof.with_name(report).read_text(encoding="utf-8"), 1, proof.stem, ())
    return proof.stem


def _audit_erasure_proof(proof: Path, compiler: list[str], batch: rocq_cache.BatchChecker, *reports: str) -> None:
    batch.register(_compile_and_audit_one(proof, compiler, reports))


def _audit_erasure_proofs_parallel(
    jobs: Sequence[tuple[Path, tuple[str, ...]]],
    compiler: list[str],
    batch: rocq_cache.BatchChecker,
) -> None:
    if not jobs:
        return
    if len(jobs) == 1:
        proof, reports = jobs[0]
        _audit_erasure_proof(proof, compiler, batch, *reports)
        return
    workers = min(os.process_cpu_count() or 1, len(jobs))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        stems = list(pool.map(lambda job: _compile_and_audit_one(job[0], compiler, job[1]), jobs))
    for stem in stems:
        batch.register(stem)


def _source_erasure_replay(*, batch: rocq_cache.BatchChecker) -> None:
    source = """module GradedSourceErasure;

record Box<T, grade q : NatExact>(T Value @ q);

definition Nat Run(Nat ignored @ NatExact(0), Nat seed @ NatExact(2)) =>
    ((Fn(Nat x @ NatExact(2)) -> Nat callback @ NatExact(1)) => callback(seed))(
        (Nat value @ NatExact(2)) =>
            match (Box<Nat, 2>(value)) as whole : Nat { Box(x) => x + x, }
    );
"""
    compiler = [*proofenv.rocq_command(), "-q"]
    directory = batch.work_dir
    audit_jobs: list[tuple[Path, tuple[str, ...]]] = []
    for domain, check, bridge, law in (
        ("NatExact", "source_check_closed", "core_source_erasure_sound", "nat_exact_erasure"),
        ("NatBound", "source_check_core_sub []", "core_source_sub_erasure_sound", "nat_bound_erasure"),
    ):
        candidate = directory / f"{domain}.hf"
        text = source.replace("NatExact", domain)
        if domain == "NatBound":
            text = text.replace("seed @ NatBound(2)", "seed @ NatBound(3)")
        candidate.write_text(text, encoding="utf-8")
        status, output, error = _source_command(candidate, "Run", "--domain", domain)
        ensure(status == 0, error)
        certificate = cast("str", json.loads(output)["gallina"])
        proof = directory / f"{domain}Replay.v"
        proof.write_text(certificate + f"""
Require Import graded_core_metatheory graded_core_erasure.
Import GradedCoreMetatheory GradedCoreErasure.

Definition call : cterm _D :=
  CApp (CApp source_closed_term_1 (CNatVal (CIdxLit 42))) (CNatVal (CIdxLit 3)).

Example call_checked : {check} call CNat = Ok [[]; []; []].
Proof. vm_compute. reflexivity. Qed.

Example call_original : eval_cterm 32 [] call = Some (RNat 6).
Proof. vm_compute. reflexivity. Qed.

Example unused_argument_erased :
  match erase_cterm [] call with
  | ECApp (ECApp (ECLam false _) ECErased) (ECNat (CIdxLit 3)) => true
  | _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

Theorem call_erased : eval_ecterm 32 [] (erase_cterm [] call) = Some (EVNat 6).
Proof.
  assert (Hwf : erasure_wf_cterm [] call) by (cbn; tauto).
  destruct ({bridge} _D 32 call CNat [[]; []; []] (RNat 6)
      {law} call_checked Hwf call_original) as (ev & Heval & Hvalue).
  cbn in Hvalue. inversion Hvalue; subst; exact Heval.
Qed.

Redirect "Assumptions{domain}" Print Assumptions call_erased.
""", encoding="utf-8")
        audit_jobs.append((proof, (f"Assumptions{domain}.out",)))
    _audit_erasure_proofs_parallel(audit_jobs, compiler, batch)


def _open_source_erasure_composition(*, batch: rocq_cache.BatchChecker) -> None:
    provider = """module GradedOpenProvider;

record Box<T, grade q : NatExact>(T Value @ q);

definition Fn(Nat x @ NatExact(1)) -> Nat Open(
    Nat ignored @ NatExact(0), Box<Nat, 2> box @ NatExact(1), Vec<Nat, (ignored)> witness @ NatExact(0)
) =>
    match (box) as whole : Fn(Nat x @ NatExact(1)) -> Nat {
        Box(value) => (Nat x @ NatExact(1)) => x + value + value,
    };
"""
    consumer = """module GradedOpenConsumer;

definition Nat Call(Fn(Nat x @ NatExact(1)) -> Nat callback @ NatExact(1)) => callback(5);
"""
    compiler = [*proofenv.rocq_command(), "-q"]
    directory = batch.work_dir
    audit_jobs: list[tuple[Path, tuple[str, ...]]] = []
    for domain, check, bridge, law in (
        ("NatExact", "source_check_core", "core_source_open_erasure_sound", "nat_exact_erasure"),
        ("NatBound", "source_check_core_sub", "core_source_open_sub_erasure_sound", "nat_bound_erasure"),
    ):
        provider_source = provider.replace("NatExact", domain)
        if domain == "NatBound":
            provider_source = provider_source.replace("Box<Nat, 2> box @ NatBound(1)", "Box<Nat, 3> box @ NatBound(2)")
        units = []
        for role, declaration, source in (("Provider", "Open", provider_source),
                                          ("Consumer", "Call", consumer.replace("NatExact", domain))):
            candidate = directory / f"{domain}{role}.hf"
            candidate.write_text(source, encoding="utf-8")
            status, output, error = _source_command(candidate, declaration, "--domain", domain)
            ensure(status == 0, error)
            units.append((f"{domain}{role}.v", cast("str", json.loads(output)["gallina"]).encode("utf-8")))
        rocq_cache.materialize_units(directory, units, compiler=compiler)

        invalid = directory / f"{domain}Invalid.hf"
        invalid.write_text(provider_source.replace("x + value + value", "x + value + value + ignored"),
                           encoding="utf-8")
        status, _, error = _source_command(invalid, "Open", "--domain", domain)
        ensure(status != 0 and "computation demand (expected 0, got 1)" in error, error)

        proof = directory / f"{domain}OpenReplay.v"
        proof.write_text(f"""From Stdlib Require Import List.
Require Import graded_domains graded_core graded_core_source graded_core_metatheory graded_core_erasure.
Require {domain}Provider {domain}Consumer.
Import ListNotations GradedDomains GradedCore GradedCoreSource GradedCoreMetatheory GradedCoreErasure.
Module Provider := {domain}Provider.
Module Consumer := {domain}Consumer.

Definition provider_input ignored : list (@crval Provider._D) := [RErased; RBox (RNat 4); RNat ignored].
Definition provider_erased_input : list (@ecval Provider._D) := [EVErased; EVBox (EVNat 4); EVErased].
Definition provider_value ignored :=
  match eval_cterm 16 (provider_input ignored) Provider.source_open_term_1 with
  | Some callback => callback
  | None => RErased
  end.

Definition provider_rows : list (list (grade Provider._D)) := [[0; 1; 0]; [0; 0; 0]; [0; 0; 0]; [0; 1]; [0]; []].
Example provider_checked :
  {check} Provider.source_open_env_1 Provider.source_open_term_1 Provider.source_open_type_1 = Ok provider_rows.
Proof. exact (f_equal (fun reports => hd (Ok []) reports) Provider.source_rows_match). Qed.

Theorem provider_related : forall ignored, exists callback,
  eval_ecterm 16 provider_erased_input (erase_cterm Provider.source_open_env_1 Provider.source_open_term_1) =
    Some callback /\\
  ValRel (eval_dcty 0 [DNat; DNat; DNat] Provider.source_open_type_1) (provider_value ignored) callback.
Proof.
  intro ignored.
  eapply {bridge} with (rows := provider_rows) (rho := provider_input ignored).
  - exact {law}.
  - exact provider_checked.
  - cbn; tauto.
  - unfold EnvRel. repeat split.
    intros [| [| [|y]]] entry Hlookup Hused.
    + exfalso; apply Hused; reflexivity.
    + inversion Hlookup; subst entry.
      exists (RBox (RNat 4)), (EVBox (EVNat 4)). repeat split.
      apply VR_Box; [discriminate | constructor].
    + exfalso; apply Hused; reflexivity.
    + destruct y; discriminate.
  - reflexivity.
Qed.

Definition consumer_rows : list (list (grade Consumer._D)) := [[1]; [0]; [0]; []].
Example consumer_checked :
  {check} Consumer.source_open_env_1 Consumer.source_open_term_1 Consumer.source_open_type_1 = Ok consumer_rows.
Proof. exact (f_equal (fun reports => hd (Ok []) reports) Consumer.source_rows_match). Qed.

Theorem open_callback_replay : forall ignored, exists callback,
  eval_ecterm 16 provider_erased_input (erase_cterm Provider.source_open_env_1 Provider.source_open_term_1) =
    Some callback /\\
  ValRel (eval_dcty 0 [DNat; DNat; DNat] Provider.source_open_type_1) (provider_value ignored) callback /\\
  eval_ecterm 16 [callback] (erase_cterm Consumer.source_open_env_1 Consumer.source_open_term_1) = Some (EVNat 13).
Proof.
  intro ignored.
  destruct (provider_related ignored) as (callback & Hprovider & Hcallback).
  assert (Henv : EnvRel [DNat] Consumer.source_open_env_1 (hd [] consumer_rows) [provider_value ignored] [callback]).
  {{ unfold EnvRel. repeat split.
     intros [|y] entry Hlookup _.
     - inversion Hlookup; subst entry.
       exists (provider_value ignored), callback. repeat split; exact Hcallback.
     - destruct y; discriminate. }}
  assert (Hwf : erasure_wf_cterm Consumer.source_open_env_1 Consumer.source_open_term_1) by (cbn; tauto).
  assert (Hrun : eval_cterm 16 [provider_value ignored] Consumer.source_open_term_1 = Some (RNat 13)) by reflexivity.
  destruct ({bridge} _ 16 [DNat] _ _ _ consumer_rows _ _ _ {law} consumer_checked Hwf Henv Hrun)
    as (result & Hconsumer & Hresult).
  inversion Hresult; subst result.
  exists callback. repeat split; assumption.
Qed.

Redirect "{domain}OpenAssumptions" Print Assumptions open_callback_replay.
""", encoding="utf-8")
        audit_jobs.append((proof, (f"{domain}OpenAssumptions.out",)))
    _audit_erasure_proofs_parallel(audit_jobs, compiler, batch)


def _asymmetric_record_erasure_replay(*, batch: rocq_cache.BatchChecker) -> None:
    source = """module GradedRecordErasure;

record Tagged(Nat Hidden @ NatExact(0), Nat Kept @ NatExact(1));

definition Nat Read(Nat n @ NatExact(1)) =>
    match (Tagged(42, n)) as whole : Nat { Tagged(hidden, kept) => kept, };
"""
    compiler = [*proofenv.rocq_command(), "-q"]
    directory = batch.work_dir
    candidate = directory / "Candidate.hf"
    candidate.write_text(source, encoding="utf-8")
    status, output, error = _source_command(candidate, "Read")
    ensure(status == 0, error)
    certificate = cast("str", json.loads(output)["gallina"])
    candidate.write_text(source.replace("=> kept,", "=> kept + hidden,"), encoding="utf-8")
    status, _, error = _source_command(candidate, "Read")
    ensure(status != 0 and "computation demand (expected 0, got 1)" in error, error)

    proof = directory / "RecordReplay.v"
    proof.write_text(certificate + """
Require Import graded_core_metatheory graded_core_erasure.
Import GradedCoreMetatheory GradedCoreErasure.

Definition call : cterm _D := CApp source_closed_term_1 (CNatVal (CIdxLit 7)).

Example call_checked : source_check_closed call CNat = Ok [[]; []; []].
Proof. vm_compute. reflexivity. Qed.

Example call_original : eval_cterm 16 [] call = Some (RNat 7).
Proof. vm_compute. reflexivity. Qed.

Example record_erases_only_hidden :
  match erase_cterm [] call with
  | ECApp (ECLam true (ECMatchRecord
      (ECRecord [(_, false, ECErased); (_, true, ECVar 0)]) (ECVar 0))) _ => true
  | _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

Theorem call_erased : eval_ecterm 16 [] (erase_cterm [] call) = Some (EVNat 7).
Proof.
  assert (Hwf : erasure_wf_cterm [] call) by (cbn; tauto).
  destruct (core_source_erasure_sound _D 16 call CNat [[]; []; []] (RNat 7)
      nat_exact_erasure call_checked Hwf call_original) as (ev & Heval & Hvalue).
  cbn in Hvalue. inversion Hvalue; subst; exact Heval.
Qed.

Redirect "RecordAssumptions" Print Assumptions call_erased.
""", encoding="utf-8")
    _audit_erasure_proof(proof, compiler, batch, "RecordAssumptions.out")


def _source_cbv_erasure_replay(*, batch: rocq_cache.BatchChecker) -> None:
    _replay(
        "graded_core_cbv_span", "GradedCoreCbvSpan",
        ("core_span_sequence_preserves_owner", "checked_scoped_consumer_erasure",
         "run_slice_argument_observations_agree", "checked_scoped_consumer_observations_agree",
         "checked_scoped_reborrow_observations_agree",
         "checked_slice_consumer_erasure_preserves_owner", "checked_nested_then_slice_erasure",
         "checked_lending_loop_erasure_preserves_owner", "lending_loop_observations_agree",
         "checked_lending_loop_observations_agree", "checked_nested_then_lending_erasure",
         "checked_lending_reborrow_observations_agree", "checked_slice_box_erasure_preserves_owner"),
        _SPAN_DEPENDENCIES,
        (("graded_cbv_span_carrier", _PRELUDE),), batch=batch,
    )
    source = """module GradedCbvSource;

definition Nat Observe(
    Nat repeated @ NatExact(2), Nat ignored @ NatExact(0), Nat last @ NatExact(1)
) =>
    repeated + repeated + last;
"""
    compiler = [*proofenv.rocq_command(), "-q"]
    directory = batch.work_dir
    audit_jobs: list[tuple[Path, tuple[str, ...]]] = []
    for domain, allowance, check, bridge, law in (
        ("NatExact", 2, "source_check_core", "core_source_cbv_erasure_sound", "nat_exact_erasure"),
        ("NatBound", 3, "source_check_core_sub", "core_source_sub_cbv_erasure_sound", "nat_bound_erasure"),
    ):
        candidate = directory / f"{domain}.hf"
        text = source.replace("NatExact(2)", f"NatExact({allowance})").replace("NatExact", domain)
        candidate.write_text(text, encoding="utf-8")
        status, output, error = _source_command(candidate, "Observe", "--domain", domain)
        ensure(status == 0, error)
        certificate = cast("str", json.loads(output)["gallina"])
        candidate.write_text(text.replace("repeated + last;", "repeated + last + ignored;"), encoding="utf-8")
        status, _, error = _source_command(candidate, "Observe", "--domain", domain)
        ensure(status != 0 and "computation demand (expected 0, got 1)" in error, error)

        proof = directory / f"{domain}CbvReplay.v"
        proof.write_text(certificate + f"""
Require Import graded_core_metatheory graded_core_erasure.
Import GradedCoreMetatheory GradedCoreErasure.

Definition argument uid allowance delta offset failure : core_cbv_argument _D nat nat :=
  {{| cbv_param := (uid, allowance);
     cbv_run := fun initial =>
       {{| core_final_state := initial + delta;
          core_trace := [initial];
          core_result :=
            match failure with
            | Some reason => CoreFailed reason
            | None => CoreReturned (initial + delta + offset)
            end |}} |}}.

Definition arguments repeated ignored failure :=
  [argument 1 {allowance} 2 repeated None; argument 2 0 5 ignored failure; argument 3 1 7 0 None].
Definition body : cidx _D := CIdxAdd (CIdxAdd (CIdxVar 2) (CIdxVar 2)) (CIdxVar 0).

Example retains_only_used_values :
  map (fun arg => erased_retain (erase_core_cbv_arg arg)) (arguments 0 0 None) = [true; false; true].
Proof. vm_compute. reflexivity. Qed.

Lemma checked_source : {check} [] source_closed_term_1 source_closed_type_1 = Ok [[]; []; []].
Proof. exact (f_equal (fun checks => hd (Ok []) checks) source_checks_match). Qed.

Lemma evaluations_agree : forall repeated ignored failure,
  erased_core_cbv_eval (arguments repeated ignored failure) [] body 1 =
  evaluate_core_cbv (arguments repeated ignored failure) [] body 1.
Proof.
  intros repeated ignored failure.
  eapply {bridge} with (theta := []) (env := []) (rows := [[]; []; []]).
  - exact {law}.
  - exact checked_source.
  - cbn; tauto.
  - apply env_rel_empty.
Qed.

Theorem return_keeps_ordered_evaluations :
  erased_core_cbv_eval (arguments 0 0 None) [] body 1 =
  {{| core_final_state := 15;
     core_trace := [CoreArgEvent 1; CoreArgReturned 3; CoreArgEvent 3; CoreArgReturned 8;
                    CoreArgEvent 8; CoreArgReturned 15];
     core_result := CoreReturned 21 |}}.
Proof. rewrite evaluations_agree. vm_compute. reflexivity. Qed.

Theorem zero_use_failure_keeps_prefix_and_skips_suffix :
  erased_core_cbv_eval (arguments 0 0 (Some 11)) [] body 1 =
  {{| core_final_state := 8;
     core_trace := [CoreArgEvent 1; CoreArgReturned 3; CoreArgEvent 3];
     core_result := CoreFailed 11 |}}.
Proof. rewrite evaluations_agree. vm_compute. reflexivity. Qed.

Lemma ignored_results_agree : forall left right failure,
  Forall2 core_cbv_arguments_agree (arguments 0 left failure) (arguments 0 right failure).
Proof.
  intros left right failure. unfold arguments.
  repeat apply Forall2_cons; try apply Forall2_nil.
  all: split; try reflexivity.
  all: intro state; destruct failure; cbn; auto.
Qed.

Theorem zero_use_value_leaves_observations_unchanged : forall left right failure,
  core_observable_execution (evaluate_core_cbv (arguments 0 left failure) [] body 1) =
  core_observable_execution (evaluate_core_cbv (arguments 0 right failure) [] body 1).
Proof.
  intros left right failure. rewrite <- !evaluations_agree.
  apply erased_core_cbv_observations_agree. apply ignored_results_agree.
Qed.

Example argument_return_instrumentation_records_both_values :
  core_trace (evaluate_core_cbv (arguments 0 0 None) [] body 1) <>
  core_trace (evaluate_core_cbv (arguments 0 9 None) [] body 1).
Proof. vm_compute. discriminate. Qed.

Example observable_return_includes_all_effects :
  core_observable_execution (erased_core_cbv_eval (arguments 0 0 None) [] body 1) =
  {{| core_final_state := 15; core_trace := [1; 3; 8]; core_result := CoreReturned 21 |}}.
Proof. rewrite return_keeps_ordered_evaluations. reflexivity. Qed.

Example observable_failure_includes_failed_argument_effect :
  core_observable_execution (erased_core_cbv_eval (arguments 0 0 (Some 11)) [] body 1) =
  {{| core_final_state := 8; core_trace := [1; 3]; core_result := CoreFailed 11 |}}.
Proof. rewrite zero_use_failure_keeps_prefix_and_skips_suffix. reflexivity. Qed.

Example retained_value_changes_observable_result :
  core_result (core_observable_execution (evaluate_core_cbv (arguments 0 0 None) [] body 1)) <>
  core_result (core_observable_execution (evaluate_core_cbv (arguments 9 0 None) [] body 1)).
Proof. vm_compute. discriminate. Qed.

Redirect "{domain}ReturnAssumptions" Print Assumptions return_keeps_ordered_evaluations.
Redirect "{domain}FailureAssumptions" Print Assumptions zero_use_failure_keeps_prefix_and_skips_suffix.
Redirect "{domain}ObservationAssumptions" Print Assumptions zero_use_value_leaves_observations_unchanged.

Require Import graded_core_cbv_span graded_cbv_span.
Import GradedCoreCbvSpan GradedCbvSpan.

Definition slices failure :=
  [store_at 1 1 15 1 {allowance} None; store_at 1 0 9 2 0 failure; store_at 0 0 17 3 1 None].
Definition scoped_arguments failure := map (core_slice_argument (D := _D) (fun q => q)) (slices failure).

Definition scoped_execution failure := erased_core_cbv_eval (scoped_arguments failure) [] body initial_owner.

Example scoped_erasure_keeps_only_used_values :
  map (fun arg => erased_retain (erase_core_cbv_arg arg)) (scoped_arguments None) = [true; false; true].
Proof. vm_compute. reflexivity. Qed.

Lemma scoped_evaluations_agree : forall failure,
  scoped_execution failure = evaluate_core_cbv (scoped_arguments failure) [] body initial_owner.
Proof.
  intros failure. unfold scoped_execution.
  eapply {bridge} with (theta := []) (env := []) (rows := [[]; []; []]).
  - exact {law}.
  - exact checked_source.
  - cbn; tauto.
  - apply env_rel_empty.
Qed.

Theorem scoped_restores_owner_and_frame : forall failure,
  let final := core_final_state (scoped_execution failure) in
  span_descriptor final = span_descriptor initial_owner /\\
  (forall index,
    (forall argument, In argument (slices failure) ->
      graded_cbv_span_carrier.holdfast_int_ne 4 (owner_index argument) index = true) ->
    span_read final index = span_read initial_owner index).
Proof. intros failure. rewrite scoped_evaluations_agree. apply core_span_sequence_preserves_owner. Qed.

Definition expected_effects offset index value :=
  [SliceBorrowed (at_index offset) (at_index 2);
   ElementWritten (at_index index) (byte value); OwnerRestored].

Theorem scoped_return_preserves_order_and_writeback :
  let executed := core_observable_execution (scoped_execution None) in
  let final := core_final_state executed in
  core_result executed = CoreReturned 12 /\\
  core_trace executed = expected_effects 1 2 15 ++ expected_effects 1 1 9 ++ expected_effects 0 0 17 /\\
  span_read final (at_index 0) = byte 17 /\\
  span_read final (at_index 1) = byte 9 /\\
  span_read final (at_index 2) = byte 15 /\\
  span_read final (at_index 3) = byte 21.
Proof. rewrite scoped_evaluations_agree. vm_compute. repeat split. Qed.

Theorem scoped_zero_use_failure_restores_before_skipping_suffix :
  let executed := core_observable_execution (scoped_execution (Some 11)) in
  let final := core_final_state executed in
  core_result executed = CoreFailed 11 /\\
  core_trace executed = expected_effects 1 2 15 ++ expected_effects 1 1 9 /\\
  span_read final (at_index 0) = byte 0 /\\
  span_read final (at_index 1) = byte 9 /\\
  span_read final (at_index 2) = byte 15 /\\
  span_read final (at_index 3) = byte 21.
Proof. rewrite scoped_evaluations_agree. vm_compute. repeat split. Qed.

Redirect "{domain}ScopedFrameAssumptions" Print Assumptions scoped_restores_owner_and_frame.
Redirect "{domain}ScopedReturnAssumptions" Print Assumptions scoped_return_preserves_order_and_writeback.
Redirect "{domain}ScopedFailureAssumptions" Print Assumptions scoped_zero_use_failure_restores_before_skipping_suffix.
""", encoding="utf-8")
        audit_jobs.append((
            proof,
            (
                f"{domain}ReturnAssumptions.out", f"{domain}FailureAssumptions.out",
                f"{domain}ObservationAssumptions.out", f"{domain}ScopedFrameAssumptions.out",
                f"{domain}ScopedReturnAssumptions.out", f"{domain}ScopedFailureAssumptions.out",
            ),
        ))
    _audit_erasure_proofs_parallel(audit_jobs, compiler, batch)


def _source_scoped_box_replay(*, batch: rocq_cache.BatchChecker) -> None:
    source = """module GradedScopedBox;

record Box<T, grade q : DOMAIN>(T Value @ q);

definition Nat Observe(Box<Nat, ALLOWANCE> packed @ DOMAIN(1)) =>
    match (packed) as whole : Nat {
        Box(n) =>
            let Fn(Vec<Nat, n> values @ DOMAIN(1)) ->
                Vec<Nat, n> identity @ DOMAIN(0) =
                (values @ DOMAIN(1)) => values
            in BODY,
    };
"""
    compiler = [*proofenv.rocq_command(), "-q"]
    audit_jobs: list[tuple[Path, tuple[str, ...]]] = []
    for domain, repeated, law in (("NatExact", 2, "nat_exact_erasure"), ("NatBound", 3, "nat_bound_erasure")):
        for allowance, body, source_value, returned, erased_payload in (
            (0, "9", "9", 9, "EVErased"), (repeated, "n + n", "payload + payload", 12, "EVNat 6"),
        ):
            nested_returned = 42 if allowance else 9
            name = f"{domain}ScopedBox{allowance}"
            candidate = batch.work_dir / f"{name}.hf"
            text = source.replace("DOMAIN", domain).replace("ALLOWANCE", str(allowance)).replace("BODY", body)
            candidate.write_text(text, encoding="utf-8")
            status, output, error = _source_command(candidate, "Observe", "--domain", domain)
            ensure(status == 0, error)
            certificate = cast("str", json.loads(output)["gallina"])
            candidate.write_text(text.replace(f"in {body},", f"in {body} + n + n,"), encoding="utf-8")
            status, _, error = _source_command(candidate, "Observe", "--domain", domain)
            ensure(status != 0 and "computation demand" in error, error)

            proof = candidate.with_suffix(".v")
            proof.write_text(certificate + f"""
Require Import graded_core_metatheory graded_core_erasure graded_core_cbv_span graded_cbv_span graded_cbv.
Import GradedCoreMetatheory GradedCoreErasure GradedCoreCbvSpan GradedCbvSpan GradedCbv.

Definition argument failure := store_at 1 1 15 2 {allowance} failure.
Definition opened failure :=
  evaluate_erased_slice_box (D := _D) 16 1 {allowance} source_open_term_1 (argument failure) initial_owner.

Example payload_representation : erased_slice_box (D := _D) {allowance} 6 = EVBox ({erased_payload}).
Proof. vm_compute. reflexivity. Qed.

Example local_type_demand_retains_both_extent_occurrences :
  match source_open_term_1 with
  | CLetBox binder _ _ _ (CLet _ _ _ annotation _ _) =>
      ctype_demand ({{| cbinder := binder; cannotation := CNat; ctype_uses := [] |}} :: source_open_env_1)
        annotation = Ok [2; 0]
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

Theorem scoped_box_preserves_execution_and_frame : forall failure,
  let final := final_state (opened failure) in
  opened failure = evaluate_slice_box 16 source_open_term_1 (argument failure) initial_owner /\\
  span_descriptor final = span_descriptor initial_owner /\\
  (forall index, graded_cbv_span_carrier.holdfast_int_ne 4 (owner_index (argument failure)) index = true ->
    span_read final index = span_read initial_owner index).
Proof.
  intro failure. unfold opened.
  eapply checked_slice_box_erasure_preserves_owner with (rows := [[1]; [0]; [0]; []]).
  - exact {law}.
  - change (source_check_core_sub source_open_env_1 source_open_term_1 source_open_type_1 = Ok [[1]; [0]; [0]; []]).
    vm_compute. reflexivity.
  - cbn; tauto.
  - intros payload _. exists ({source_value}). reflexivity.
Qed.

Definition expected_final := span_write initial_owner (at_index 2) (byte 15).
Definition expected_trace := [SliceBorrowed (at_index 1) (at_index 2);
  ElementWritten (at_index 2) (byte 15); OwnerRestored].

Theorem scoped_box_returns_after_writeback_and_restoration :
  opened None = {{| final_state := expected_final; trace := expected_trace; result := Returned {returned} |}}.
Proof.
  rewrite (proj1 (scoped_box_preserves_execution_and_frame None)).
  vm_compute. reflexivity.
Qed.

Theorem scoped_box_failure_preserves_writeback_and_restoration :
  opened (Some 11) = {{| final_state := expected_final; trace := expected_trace; result := Failed 11 |}}.
Proof.
  rewrite (proj1 (scoped_box_preserves_execution_and_frame (Some 11))).
  vm_compute. reflexivity.
Qed.

Redirect "{name}Return" Print Assumptions scoped_box_returns_after_writeback_and_restoration.
Redirect "{name}Failure" Print Assumptions scoped_box_failure_preserves_writeback_and_restoration.

Definition nested_argument offset failure :=
  {{| outer_start := at_index 1; outer_length := at_index 3;
     inner_slice := store_at offset 1 15 2 {allowance} failure |}}.
Definition nested_box_input payload : list (@crval _D) := [RBox (RNat payload)].
Definition nested_erased_box_input payload : list (@ecval _D) := [erased_slice_box (D := _D) {allowance} payload].
Definition nested_opened evaluated :=
  evaluate_erased_scoped_consumer 16 source_open_env_1 source_open_term_1 nested_erased_box_input evaluated.

Theorem nested_box_preserves_execution_and_frame : forall owner offset failure,
  let argument := nested_argument offset failure in
  let evaluated := run_nested_slice_argument argument owner in
  let opened := nested_opened evaluated in
  let final := final_state opened in
  opened = evaluate_scoped_consumer 16 source_open_term_1 nested_box_input evaluated /\\
  span_descriptor final = span_descriptor owner /\\
  (forall index, graded_cbv_span_carrier.holdfast_int_ne 4 (nested_owner_index argument) index = true ->
    span_read final index = span_read owner index).
Proof.
  intros owner offset failure. cbn zeta. unfold nested_opened.
  assert (checked : source_check_core_sub source_open_env_1 source_open_term_1 CNat = Ok [[1]; [0]; [0]; []])
    by (vm_compute; reflexivity).
  assert (well_formed : erasure_wf_cterm source_open_env_1 source_open_term_1) by (cbn; tauto).
  assert (returns : forall payload, exists value,
    eval_cterm 16 (nested_box_input payload) source_open_term_1 = Some (RNat value)).
  {{ intros payload. exists ({source_value}). reflexivity. }}
  destruct (checked_scoped_consumer_erasure _D 16 [DNat] source_open_env_1 source_open_term_1 _
    nested_box_input nested_erased_box_input (run_nested_slice_argument (nested_argument offset failure) owner)
    {law} checked well_formed (slice_box_env_rel _D 1 {allowance} [1]) (fun payload _ => returns payload))
    as [agrees state].
  split; [exact agrees |].
  pose proof (nested_slice_argument_preserves_owner (nested_argument offset failure) owner) as preserved.
  cbn zeta in preserved. now rewrite <- state in preserved.
Qed.

Definition nested_final := span_write initial_owner (at_index 3) (byte 15).
Definition nested_trace := [SliceBorrowed (at_index 1) (at_index 3); SliceBorrowed (at_index 1) (at_index 2);
  ElementWritten (at_index 3) (byte 15); OwnerRestored; OwnerRestored].

Theorem nested_box_reuses_one_evaluation_and_restores_both_loans :
  nested_opened (run_nested_slice_argument (nested_argument 1 None) initial_owner) =
    {{| final_state := nested_final; trace := nested_trace; result := Returned {nested_returned} |}}.
Proof. rewrite (proj1 (nested_box_preserves_execution_and_frame initial_owner 1 None)). vm_compute. reflexivity. Qed.

Theorem nested_argument_failure_keeps_writeback_and_both_restorations :
  nested_opened (run_nested_slice_argument (nested_argument 1 (Some 11)) initial_owner) =
    {{| final_state := nested_final; trace := nested_trace; result := Failed 11 |}}.
Proof. rewrite (proj1 (nested_box_preserves_execution_and_frame initial_owner 1 (Some 11))). vm_compute. reflexivity. Qed.

Theorem invalid_inner_range_restores_only_the_outer_loan :
  nested_opened (run_nested_slice_argument (nested_argument 2 None) initial_owner) =
    {{| final_state := initial_owner; trace := [SliceBorrowed (at_index 1) (at_index 3); OwnerRestored];
       result := Failed 0 |}}.
Proof. rewrite (proj1 (nested_box_preserves_execution_and_frame initial_owner 2 None)). vm_compute. reflexivity. Qed.

Redirect "{name}NestedFrame" Print Assumptions nested_box_preserves_execution_and_frame.
Redirect "{name}NestedReturn" Print Assumptions nested_box_reuses_one_evaluation_and_restores_both_loans.
Redirect "{name}NestedFailure" Print Assumptions nested_argument_failure_keeps_writeback_and_both_restorations.
Redirect "{name}InnerRefusal" Print Assumptions invalid_inner_range_restores_only_the_outer_loan.
""", encoding="utf-8")
            audit_jobs.append((
                proof,
                (
                    f"{name}Return.out", f"{name}Failure.out", f"{name}NestedFrame.out",
                    f"{name}NestedReturn.out", f"{name}NestedFailure.out", f"{name}InnerRefusal.out",
                ),
            ))
    _audit_erasure_proofs_parallel(audit_jobs, compiler, batch)


def _source_scoped_record_replay(*, batch: rocq_cache.BatchChecker) -> None:
    source = """module GradedScopedRecord;

record Observation(Nat Extent @ DOMAIN(0), Nat Counter @ DOMAIN(REPEATED));

definition Nat Observe(Nat extent @ DOMAIN(ALLOWANCE)) =>
    match (Observation(extent, COUNTER)) as whole : Nat {
        Observation(n, counter) =>
            let Fn(Vec<Nat, n> values @ DOMAIN(1)) ->
                Vec<Nat, n> identity @ DOMAIN(0) =
                (values @ DOMAIN(1)) => values
            in counter + counter,
    };
"""
    compiler = [*proofenv.rocq_command(), "-q"]
    audit_jobs: list[tuple[Path, tuple[str, ...]]] = []
    for domain, repeated, law in (("NatExact", 2, "nat_exact_erasure"), ("NatBound", 3, "nat_bound_erasure")):
        for allowance, counter, value, returned, alternate_returned in (
            (0, "4", "8", 8, 8), (repeated, "extent", "payload + payload", 12, 20),
        ):
            erased_input = "EVNat payload" if allowance else "EVErased"
            input_relation = ("exists (RNat payload), (EVNat payload). repeat split; constructor."
                              if allowance else "exfalso; apply used; reflexivity.")
            name = f"{domain}ScopedRecord{allowance}"
            candidate = batch.work_dir / f"{name}.hf"
            text = (source.replace("DOMAIN", domain).replace("REPEATED", str(repeated))
                    .replace("ALLOWANCE", str(allowance)).replace("COUNTER", counter))
            candidate.write_text(text, encoding="utf-8")
            status, output, error = _source_command(candidate, "Observe", "--domain", domain)
            ensure(status == 0, error)
            certificate = cast("str", json.loads(output)["gallina"])
            candidate.write_text(text.replace("in counter + counter,", "in counter + counter + n,"), encoding="utf-8")
            status, _, error = _source_command(candidate, "Observe", "--domain", domain)
            ensure(status != 0 and "computation demand (expected 0, got 1)" in error, error)

            proof = candidate.with_suffix(".v")
            proof.write_text(certificate + f"""
Require Import graded_core_metatheory graded_core_erasure graded_core_cbv_span graded_cbv_span graded_cbv.
Import GradedCoreMetatheory GradedCoreErasure GradedCoreCbvSpan GradedCbvSpan GradedCbv.

Definition argument failure := store_at 1 1 15 1 {allowance} failure.
Definition source_input payload : list (@crval _D) := [RNat payload].
Definition erased_input (payload : nat) : list (@ecval _D) := [{erased_input}].
Definition opened owner failure :=
  evaluate_erased_slice_consumer 16 source_open_env_1 source_open_term_1 erased_input (argument failure) owner.

Example type_only_extent_occurs_in_both_callback_types :
  match source_open_term_1 with
  | CMatchRecord _ _ _ (CRecordMk _ fields) binders (CLet _ _ _ annotation _ _) =>
      match extend_record_env source_open_env_1 binders (map (fun '(i, q, ty, _) => (i, q, ty)) fields) with
      | Ok env => ctype_demand env annotation = Ok [0; 2; 0]
      | Err _ => False
      end
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

Example erased_record_retains_only_the_counter :
  match erase_cterm source_open_env_1 source_open_term_1 with
  | ECMatchRecord scrutinee _ =>
      eval_ecterm 16 (erased_input 6) scrutinee = Some (EVRecord [(0, EVErased); (1, EVNat {returned // 2})])
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

Theorem scoped_record_preserves_execution_and_frame : forall owner failure,
  let final := final_state (opened owner failure) in
  opened owner failure = evaluate_slice_consumer 16 source_open_term_1 source_input (argument failure) owner /\\
  span_descriptor final = span_descriptor owner /\\
  (forall index, graded_cbv_span_carrier.holdfast_int_ne 4 (owner_index (argument failure)) index = true ->
    span_read final index = span_read owner index).
Proof.
  intros owner failure. unfold opened.
  eapply checked_slice_consumer_erasure_preserves_owner with (theta := [DNat]) (rows := [[{allowance}]; [0]; [0]; []]).
  - exact {law}.
  - change (source_check_core_sub source_open_env_1 source_open_term_1 source_open_type_1 =
      Ok [[{allowance}]; [0]; [0]; []]).
    vm_compute. reflexivity.
  - cbn; tauto.
  - intros payload. cbn [hd]. unfold EnvRel. repeat split.
    intros [| index] entry found used; [| destruct index; discriminate].
    inversion found; subst entry. {input_relation}
  - intros payload _. exists ({value}). reflexivity.
Qed.

Definition expected_final := span_write initial_owner (at_index 2) (byte 15).
Definition expected_trace := [SliceBorrowed (at_index 1) (at_index 2);
  ElementWritten (at_index 2) (byte 15); OwnerRestored].

Theorem scoped_record_returns_after_writeback_and_restoration :
  opened initial_owner None = {{| final_state := expected_final; trace := expected_trace; result := Returned {returned} |}}.
Proof. rewrite (proj1 (scoped_record_preserves_execution_and_frame initial_owner None)). vm_compute. reflexivity. Qed.

Theorem scoped_record_failure_preserves_writeback_and_restoration :
  opened initial_owner (Some 11) = {{| final_state := expected_final; trace := expected_trace; result := Failed 11 |}}.
Proof. rewrite (proj1 (scoped_record_preserves_execution_and_frame initial_owner (Some 11))). vm_compute. reflexivity. Qed.

Theorem changed_payload_observation :
  let actual := opened (span_write initial_owner (at_index 2) (byte 10)) None in
  (trace actual, result actual) = (expected_trace, Returned {alternate_returned}).
Proof. vm_compute. reflexivity. Qed.

""" + _closed_assumption_script((
                "changed_payload_observation",
                "scoped_record_returns_after_writeback_and_restoration",
                "scoped_record_failure_preserves_writeback_and_restoration",
            ), report=f"{name}Assumptions"), encoding="utf-8")
            audit_jobs.append((proof, (f"{name}Assumptions.out",)))
    _audit_erasure_proofs_parallel(audit_jobs, compiler, batch)


def _source_scoped_sum_replay(*, batch: rocq_cache.BatchChecker) -> None:
    source = """module GradedScopedSum;

union Reading<A, B> {
    Skipped(A value);
    Sampled(B value);
}
record Box<T, grade q : DOMAIN>(T Value @ q);

definition Nat Decode(Reading<Box<Nat, 0>, Box<Nat, ALLOWANCE>> reading @ DOMAIN(1)) =>
    match (reading) as whole : Nat {
        Skipped(boxed) =>
            match (boxed) as skipped : Nat {
                Box(extent) =>
                    let Fn(Vec<Nat, extent> values @ DOMAIN(1)) ->
                        Vec<Nat, extent> identity @ DOMAIN(0) =
                        (values @ DOMAIN(1)) => values
                    in 4,
            },
        Sampled(boxed) =>
            match (boxed) as sampled : Nat { Box(counter) => counter + counter, },
    };
"""
    compiler = [*proofenv.rocq_command(), "-q"]
    audit_jobs: list[tuple[Path, tuple[str, ...]]] = []
    for domain, allowance, law in (("NatExact", 2, "nat_exact_erasure"), ("NatBound", 3, "nat_bound_erasure")):
        name = f"{domain}ScopedSum"
        candidate = batch.work_dir / f"{name}.hf"
        text = source.replace("DOMAIN", domain).replace("ALLOWANCE", str(allowance))
        candidate.write_text(text, encoding="utf-8")
        status, output, error = _source_command(candidate, "Decode", "--domain", domain)
        ensure(status == 0, error)
        certificate = cast("str", json.loads(output)["gallina"])
        for invalid, diagnostic in (
            (text.replace("in 4,", "in 4 + extent,"), "computation demand (expected 0, got 1)"),
            (text.replace(f"Box<Nat, {allowance}>", "Box<Nat, 1>"), "computation demand (expected 1, got 2)"),
        ):
            candidate.write_text(invalid, encoding="utf-8")
            status, _, error = _source_command(candidate, "Decode", "--domain", domain)
            ensure(status != 0 and diagnostic in error, error)

        proof = candidate.with_suffix(".v")
        proof.write_text(certificate + f"""
Require Import graded_core_metatheory graded_core_erasure graded_core_cbv_span graded_cbv_span graded_cbv.
Import GradedCoreMetatheory GradedCoreErasure GradedCoreCbvSpan GradedCbvSpan GradedCbv.

Definition argument failure := store_at 1 1 15 1 1 failure.
Definition source_input (sampled : bool) payload : list (@crval _D) :=
  [if sampled then RInr (RBox (RNat payload)) else RInl (RBox (RNat payload))].
Definition erased_input (sampled : bool) payload : list (@ecval _D) :=
  [if sampled then EVInr (erased_slice_box (D := _D) {allowance} payload)
   else EVInl (erased_slice_box (D := _D) 0 payload)].
Definition decoded sampled owner failure :=
  evaluate_erased_slice_consumer 16 source_open_env_1 source_open_term_1
    (erased_input sampled) (argument failure) owner.

Example skipped_extent_retains_both_type_uses :
  match source_open_term_1 with
  | CMatchSum skipped _ _ _ _ _ (CLetBox extent _ _ _ (CLet _ _ _ annotation _ _)) _ =>
      ctype_demand ({{| cbinder := extent; cannotation := CNat; ctype_uses := [] |}} ::
                    {{| cbinder := skipped; cannotation := CBox (D := _D) 0 CNat; ctype_uses := [] |}} ::
                    source_open_env_1) annotation = Ok [2; 0; 0]
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

Example sum_erasure_preserves_tags_and_retains_only_the_sampled_payload :
  erased_input false 6 = [EVInl (EVBox EVErased)] /\\
  erased_input true 6 = [EVInr (EVBox (EVNat 6))].
Proof. split; vm_compute; reflexivity. Qed.

Definition sum_shape := DSum (DBox (D := _D) 0 DNat) (DBox (D := _D) {allowance} DNat).

Lemma sum_inputs_related : forall sampled payload,
  EnvRel [sum_shape] source_open_env_1 [1] (source_input sampled payload) (erased_input sampled payload).
Proof.
  intros sampled payload. unfold EnvRel. repeat split.
  intros [| [| index]] entry found _; [| discriminate | discriminate].
  inversion found; subst entry. destruct sampled; cbn.
  - eexists; eexists. repeat split; try reflexivity.
    apply VR_Sum_Inr, VR_Box; [discriminate | constructor].
  - eexists; eexists. repeat split; try reflexivity. apply VR_Sum_Inl.
    change (ValRel (DBox (D := _D) zero DNat) (RBox (RNat payload)) (EVBox EVErased)).
    apply VR_Box_Zero.
Qed.

Theorem scoped_sum_preserves_execution_and_frame : forall sampled owner failure,
  let final := final_state (decoded sampled owner failure) in
  decoded sampled owner failure =
    evaluate_slice_consumer 16 source_open_term_1 (source_input sampled) (argument failure) owner /\\
  span_descriptor final = span_descriptor owner /\\
  (forall index, graded_cbv_span_carrier.holdfast_int_ne 4 (owner_index (argument failure)) index = true ->
    span_read final index = span_read owner index).
Proof.
  intros sampled owner failure. unfold decoded.
  eapply checked_slice_consumer_erasure_preserves_owner with
    (theta := [sum_shape]) (rows := [[1]; [0]; [0]; []]).
  - exact {law}.
  - vm_compute. reflexivity.
  - cbn; tauto.
  - apply sum_inputs_related.
  - intros payload _. destruct sampled; [exists (payload + payload) | exists 4]; reflexivity.
Qed.

Definition expected_final := span_write initial_owner (at_index 2) (byte 15).
Definition expected_trace := [SliceBorrowed (at_index 1) (at_index 2);
  ElementWritten (at_index 2) (byte 15); OwnerRestored].

Theorem both_sum_alternatives_return_after_restoration : forall sampled,
  decoded sampled initial_owner None =
    {{| final_state := expected_final; trace := expected_trace;
       result := Returned (if sampled then 12 else 4) |}}.
Proof.
  intro sampled. rewrite (proj1 (scoped_sum_preserves_execution_and_frame sampled initial_owner None)).
  destruct sampled; vm_compute; reflexivity.
Qed.

Theorem failing_sum_argument_keeps_writeback_and_restoration : forall sampled,
  decoded sampled initial_owner (Some 11) =
    {{| final_state := expected_final; trace := expected_trace; result := Failed 11 |}}.
Proof.
  intro sampled. rewrite (proj1 (scoped_sum_preserves_execution_and_frame sampled initial_owner (Some 11))).
  destruct sampled; vm_compute; reflexivity.
Qed.

Definition changed_owner := span_write initial_owner (at_index 2) (byte 10).

Theorem changing_the_erased_byte_preserves_source_observations : forall failure,
  let original := evaluate_slice_consumer 16 source_open_term_1
    (source_input false) (argument failure) initial_owner in
  let changed := evaluate_slice_consumer 16 source_open_term_1
    (source_input false) (argument failure) changed_owner in
  span_state_agrees (final_state original) (final_state changed) /\\
  trace original = trace changed /\\
  result original = result changed.
Proof.
  intro failure. cbn zeta. unfold evaluate_slice_consumer.
  apply (checked_scoped_consumer_observations_agree _D 16 [sum_shape] source_open_env_1
    source_open_term_1 [[1]; [0]; [0]; []]).
  - exact {law}.
  - vm_compute. reflexivity.
  - cbn; tauto.
  - split; [reflexivity |]. intro index.
    change (span_read expected_final index =
      span_read (span_write changed_owner (at_index 2) (byte 15)) index).
    unfold expected_final, changed_owner, span_read, span_write.
    cbn [graded_cbv_span_carrier.holdfast_Span_Read graded_cbv_span_carrier.holdfast_Span_Write
      graded_cbv_span_carrier.holdfast_Span_Store graded_cbv_span_carrier.holdfast_store_lookup].
    destruct (graded_cbv_span_carrier.holdfast_int_eq 4 index (at_index 2)); reflexivity.
  - reflexivity.
  - destruct failure as [reason |]; [reflexivity |].
    exists (erased_input false 6), 4, 4.
    split; [apply (sum_inputs_related false 6) |].
    split; [apply (sum_inputs_related false 10) |].
    split; reflexivity.
Qed.

Theorem changing_the_sampled_byte_changes_the_result :
  (trace (decoded true changed_owner None), result (decoded true changed_owner None)) =
  (expected_trace, Returned 20).
Proof. vm_compute. reflexivity. Qed.

Redirect "{name}Frame" Print Assumptions scoped_sum_preserves_execution_and_frame.
Redirect "{name}Return" Print Assumptions both_sum_alternatives_return_after_restoration.
Redirect "{name}Failure" Print Assumptions failing_sum_argument_keeps_writeback_and_restoration.
Redirect "{name}Erased" Print Assumptions changing_the_erased_byte_preserves_source_observations.
Redirect "{name}Changed" Print Assumptions changing_the_sampled_byte_changes_the_result.
""", encoding="utf-8")
        audit_jobs.append((
            proof,
            (
                f"{name}Frame.out", f"{name}Return.out", f"{name}Failure.out",
                f"{name}Erased.out", f"{name}Changed.out",
            ),
        ))
    _audit_erasure_proofs_parallel(audit_jobs, compiler, batch)


def _source_scoped_record_reborrow_replay(*, batch: rocq_cache.BatchChecker) -> None:
    source = """module GradedScopedRecordReborrow;

record Observation(Nat Extent @ DOMAIN(0), Nat Counter @ DOMAIN(ALLOWANCE));

definition Nat Observe(Nat extent @ DOMAIN(0), Nat sample @ DOMAIN(ALLOWANCE)) =>
    match (Observation(extent, sample)) as whole : Nat {
        Observation(n, counter) =>
            let Fn(Vec<Nat, n> values @ DOMAIN(1)) ->
                Vec<Nat, n> identity @ DOMAIN(0) =
                (values @ DOMAIN(1)) => values
            in counter + counter,
    };
"""
    compiler = [*proofenv.rocq_command(), "-q"]
    audit_jobs: list[tuple[Path, tuple[str, ...]]] = []
    for domain, allowance, law in (("NatExact", 2, "nat_exact_erasure"), ("NatBound", 3, "nat_bound_erasure")):
        name = f"{domain}ScopedRecordReborrow"
        candidate = batch.work_dir / f"{name}.hf"
        text = source.replace("DOMAIN", domain).replace("ALLOWANCE", str(allowance))
        candidate.write_text(text, encoding="utf-8")
        status, output, error = _source_command(candidate, "Observe", "--domain", domain)
        ensure(status == 0, error)
        certificate = cast("str", json.loads(output)["gallina"])
        candidate.write_text(text.replace("in counter + counter,", "in counter + counter + n,"), encoding="utf-8")
        status, _, error = _source_command(candidate, "Observe", "--domain", domain)
        ensure(status != 0 and "computation demand (expected 0, got 1)" in error, error)

        proof = candidate.with_suffix(".v")
        proof.write_text(certificate + f"""
Require Import graded_core_metatheory graded_core_erasure graded_core_cbv_span graded_cbv_span graded_cbv.
Import GradedCoreMetatheory GradedCoreErasure GradedCoreCbvSpan GradedCbvSpan GradedCbv.

Definition save_extent failure :=
  {{| outer_start := at_index 1; outer_length := at_index 3;
     inner_slice := store_at 1 1 15 1 0 failure |}}.
Definition sample_counter failure := store_at 2 1 33 2 {allowance} failure.
Definition source_input extent sample : list (@crval _D) := [RNat sample; RNat extent].
Definition erased_input (extent : nat) sample : list (@ecval _D) := [EVNat sample; EVErased].
Definition evaluated owner first_failure second_failure :=
  continue_scoped_execution (run_nested_slice_argument (save_extent first_failure) owner) (fun extent after =>
    evaluate_erased_slice_consumer 16 source_open_env_1 source_open_term_1
      (erased_input extent) (sample_counter second_failure) after).
Definition source_evaluated owner first_failure second_failure :=
  continue_scoped_execution (run_nested_slice_argument (save_extent first_failure) owner) (fun extent after =>
    evaluate_slice_consumer 16 source_open_term_1 (source_input extent) (sample_counter second_failure) after).

Example type_only_extent_retains_both_callback_dependencies :
  match source_open_term_1 with
  | CMatchRecord _ _ _ (CRecordMk _ fields) binders (CLet _ _ _ annotation _ _) =>
      match extend_record_env source_open_env_1 binders (map (fun '(i, q, ty, _) => (i, q, ty)) fields) with
      | Ok env => ctype_demand env annotation = Ok [0; 2; 0; 0]
      | Err _ => False
      end
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

Definition demand_rows : list (list nat) := [[{allowance}; 0]; [0; 0]; [0; 0]; [0]; []].

Lemma record_checked : source_check_core_sub source_open_env_1 source_open_term_1 CNat = Ok demand_rows.
Proof. vm_compute. reflexivity. Qed.

Lemma record_erasure_wf : erasure_wf_cterm source_open_env_1 source_open_term_1.
Proof. cbn; tauto. Qed.

Lemma record_inputs_related : forall extent sample, EnvRel [DNat; DNat] source_open_env_1 (hd [] demand_rows)
    (source_input extent sample) (erased_input extent sample).
Proof.
  intros extent sample. unfold EnvRel. repeat split.
  intros [| [| index]] entry found used; [| | destruct index; discriminate].
  - inversion found; subst entry. exists (RNat sample), (EVNat sample). repeat split; constructor.
  - exfalso. apply used. reflexivity.
Qed.

Theorem record_reborrow_preserves_execution_and_frame : forall owner first_failure second_failure,
  let erased := evaluated owner first_failure second_failure in
  let final := final_state erased in
  erased = source_evaluated owner first_failure second_failure /\\
  span_descriptor final = span_descriptor owner /\\
  (forall index, graded_cbv_span_carrier.holdfast_int_ne 4 (at_index 3) index = true ->
    span_read final index = span_read owner index).
Proof.
  intros owner first_failure second_failure. cbn zeta. unfold evaluated, source_evaluated.
  pose proof (checked_nested_then_slice_erasure _D 16 [DNat; DNat] source_open_env_1
    source_open_term_1 demand_rows source_input erased_input
    (save_extent first_failure) (sample_counter second_failure) owner {law}
    record_checked record_erasure_wf record_inputs_related) as preserved.
  assert (returns : forall extent sample, exists value,
    eval_cterm 16 (source_input extent sample) source_open_term_1 = Some (RNat value)).
  {{ intros extent sample. exists (sample + sample). reflexivity. }}
  destruct (preserved (fun extent sample _ _ => returns extent sample))
    as [agrees [descriptor frame]].
  repeat split; try assumption.
  intros index outside. apply frame; exact outside.
Qed.

Definition after_extent owner := span_write owner (at_index 3) (byte 15).
Definition after_counter owner := span_write (after_extent owner) (at_index 3) (byte 33).
Definition extent_trace := [SliceBorrowed (at_index 1) (at_index 3); SliceBorrowed (at_index 1) (at_index 2);
  ElementWritten (at_index 3) (byte 15); OwnerRestored; OwnerRestored].
Definition counter_trace := [SliceBorrowed (at_index 2) (at_index 2);
  ElementWritten (at_index 3) (byte 33); OwnerRestored].

Theorem reborrow_reads_the_restored_write :
  evaluated initial_owner None None =
    {{| final_state := after_counter initial_owner; trace := extent_trace ++ counter_trace; result := Returned 30 |}}.
Proof. rewrite (proj1 (record_reborrow_preserves_execution_and_frame initial_owner None None)). vm_compute. reflexivity. Qed.

Definition changed_extent_owner := span_write initial_owner (at_index 3) (byte 10).

Lemma saved_extent_outcomes : forall failure,
  result (run_nested_slice_argument (save_extent failure) initial_owner) =
    (match failure with Some reason => Failed reason | None => Returned 21 end) /\\
  result (run_nested_slice_argument (save_extent failure) changed_extent_owner) =
    (match failure with Some reason => Failed reason | None => Returned 10 end).
Proof. intro failure. vm_compute. split; reflexivity. Qed.

Lemma overwritten_extents_leave_related_owners :
  span_state_agrees (after_extent initial_owner) (after_extent changed_extent_owner).
Proof.
  split; [reflexivity |]. intro index.
  unfold after_extent, changed_extent_owner, span_read, span_write.
  cbn [graded_cbv_span_carrier.holdfast_Span_Read graded_cbv_span_carrier.holdfast_Span_Write
    graded_cbv_span_carrier.holdfast_Span_Store graded_cbv_span_carrier.holdfast_store_lookup].
  destruct (graded_cbv_span_carrier.holdfast_int_eq 4 index (at_index 3)); reflexivity.
Qed.

Theorem changed_type_only_value_has_the_same_observations : forall first_failure second_failure,
  span_execution_agrees
    (source_evaluated initial_owner first_failure second_failure)
    (source_evaluated changed_extent_owner first_failure second_failure).
Proof.
  intros first_failure second_failure. unfold source_evaluated.
  apply (checked_scoped_reborrow_observations_agree _D 16 [DNat; DNat] source_open_env_1
    source_open_term_1 demand_rows source_input (sample_counter second_failure) _ _
    {law} record_checked record_erasure_wf).
  - apply overwritten_extents_leave_related_owners.
  - reflexivity.
  - destruct (saved_extent_outcomes first_failure) as [left_outcome right_outcome].
    rewrite left_outcome, right_outcome.
    destruct first_failure as [reason |]; [reflexivity |].
    intro payload. exists (erased_input 21 payload), (payload + payload), (payload + payload).
    split; [apply (record_inputs_related 21 payload) |].
    split; [apply (record_inputs_related 10 payload) |].
    split; reflexivity.
Qed.

Theorem a_changed_frame_byte_remains_observable_after_the_reborrow :
  ~ span_execution_agrees (source_evaluated initial_owner None None)
    (source_evaluated (span_write initial_owner (at_index 2) (byte 10)) None None).
Proof.
  intros [[_ reads] _]. specialize (reads (at_index 2)). vm_compute in reads. discriminate.
Qed.

Theorem zero_use_argument_failure_skips_reborrow :
  evaluated initial_owner (Some 11) None =
    {{| final_state := after_extent initial_owner; trace := extent_trace; result := Failed 11 |}}.
Proof. rewrite (proj1 (record_reborrow_preserves_execution_and_frame initial_owner (Some 11) None)). vm_compute. reflexivity. Qed.

Theorem later_argument_failure_keeps_both_writebacks :
  evaluated initial_owner None (Some 19) =
    {{| final_state := after_counter initial_owner; trace := extent_trace ++ counter_trace; result := Failed 19 |}}.
Proof. rewrite (proj1 (record_reborrow_preserves_execution_and_frame initial_owner None (Some 19))). vm_compute. reflexivity. Qed.

Definition run_source_loop extent steps accept owner :=
  run_lending_loop steps (select_span_sample 16 source_open_term_1 (source_input extent)) accept owner.
Definition run_erased_loop extent steps accept owner :=
  run_lending_loop steps
    (select_erased_span_sample 16 source_open_env_1 source_open_term_1 (erased_input extent)) accept owner.

Theorem lending_loop_uses_the_same_view_and_frame_after_erasure : forall extent steps accept owner,
  let erased := run_erased_loop extent steps accept owner in
  erased = run_source_loop extent steps accept owner /\\
  span_descriptor (lending_owner erased) = span_descriptor owner /\\
  (forall index,
    (forall value, ~ In (ElementWritten index value) (lending_trace erased)) ->
    span_read (lending_owner erased) index = span_read owner index).
Proof.
  intros extent steps accept owner. cbn zeta. unfold run_erased_loop, run_source_loop.
  apply (checked_lending_loop_erasure_preserves_owner _D 16 [DNat; DNat]
    source_open_env_1 source_open_term_1 demand_rows (source_input extent) (erased_input extent)
    steps accept owner {law} record_checked record_erasure_wf (record_inputs_related extent)).
  intro sample. exists (sample + sample). reflexivity.
Qed.

Theorem changed_type_only_extent_preserves_lending_observations : forall steps accept,
  lending_execution_agrees
    (run_source_loop 21 steps accept (after_extent initial_owner))
    (run_source_loop 10 steps accept (after_extent changed_extent_owner)).
Proof.
  intros steps accept. unfold run_source_loop.
  apply (checked_lending_loop_observations_agree _D 16 [DNat; DNat]
    source_open_env_1 source_open_term_1 demand_rows (source_input 21) (source_input 10)
    (erased_input 21) steps accept _ _ {law} record_checked record_erasure_wf).
  - apply (record_inputs_related 21).
  - apply (record_inputs_related 10).
  - intro sample. exists (sample + sample). reflexivity.
  - intro sample. exists (sample + sample). reflexivity.
  - apply overwritten_extents_leave_related_owners.
Qed.

Definition lending_step base failure := store_at base 1 9 2 {allowance} failure.
Definition lending_steps := map (fun base => lending_step base None) [0; 1; 2].
Definition marked index owner := span_write owner (at_index index) (byte 9).
Definition mark_trace start index :=
  [SliceBorrowed (at_index start) (at_index 2); ElementWritten (at_index index) (byte 9); OwnerRestored].
Definition observe_lending_view execution :=
  match lending_result execution with
  | LendingView selected => Some (span_descriptor selected, span_read selected (at_index 0))
  | _ => None
  end.

Theorem lending_loop_hit_returns_a_read_only_owner_view :
  let hit := run_erased_loop 21 lending_steps true initial_owner in
  observe_lending_view hit = Some ((at_index 13, at_index 1, true, true, false), byte 6) /\\
  lending_owner hit = marked 1 initial_owner /\\ lending_trace hit = mark_trace 0 1.
Proof.
  cbn zeta. rewrite (proj1 (lending_loop_uses_the_same_view_and_frame_after_erasure 21 lending_steps true initial_owner)).
  vm_compute. repeat split; reflexivity.
Qed.

Theorem changed_retained_lending_sample_changes_the_returned_view :
  let descriptor := (at_index 13, at_index 1, true, true, false) in
  observe_lending_view (run_source_loop 21 lending_steps true (after_extent initial_owner)) =
    Some (descriptor, byte 6) /\\
  observe_lending_view (run_source_loop 10 lending_steps true
    (span_write (after_extent changed_extent_owner) (at_index 2) (byte 10))) =
      Some (descriptor, byte 10).
Proof. vm_compute. split; reflexivity. Qed.

Theorem lending_loop_exits_keep_only_the_executed_writebacks :
  run_erased_loop 10 lending_steps false initial_owner =
    {{| lending_owner := marked 1 initial_owner; lending_trace := mark_trace 0 1;
       lending_result := LendingBreak |}} /\\
  run_erased_loop 21 lending_steps true empty_owner =
    {{| lending_owner := marked 3 (marked 2 (marked 1 empty_owner));
       lending_trace := mark_trace 0 1 ++ mark_trace 1 2 ++ mark_trace 2 3;
       lending_result := LendingExhausted |}} /\\
  run_erased_loop 21 [] true initial_owner = stop_lending initial_owner LendingExhausted /\\
  run_erased_loop 21 [lending_step 0 None; lending_step 1 (Some 19); lending_step 2 None] true empty_owner =
    {{| lending_owner := marked 2 (marked 1 empty_owner); lending_trace := mark_trace 0 1 ++ mark_trace 1 2;
       lending_result := LendingFailed 19 |}} /\\
  run_erased_loop 21 [lending_step 0 None; lending_step 3 None] true initial_owner =
    {{| lending_owner := marked 1 initial_owner; lending_trace := mark_trace 0 1;
       lending_result := LendingFailed 0 |}}.
Proof. vm_compute. repeat split; reflexivity. Qed.

Definition source_nested_lending owner failure steps accept :=
  continue_lending_execution (run_nested_slice_argument (save_extent failure) owner)
    (fun extent after => run_source_loop extent steps accept after).
Definition erased_nested_lending owner failure steps accept :=
  continue_lending_execution (run_nested_slice_argument (save_extent failure) owner)
    (fun _ after => run_erased_loop 0 steps accept after).

Theorem nested_lending_erasure_preserves_the_combined_trace_and_frame : forall owner failure steps accept,
  let erased := erased_nested_lending owner failure steps accept in
  erased = source_nested_lending owner failure steps accept /\\
  span_descriptor (lending_owner erased) = span_descriptor owner /\\
  (forall index,
    (forall value, ~ In (ElementWritten index value) (lending_trace erased)) ->
    span_read (lending_owner erased) index = span_read owner index).
Proof.
  intros owner failure steps accept. cbn zeta.
  apply (checked_nested_then_lending_erasure _D 16 [DNat; DNat]
    source_open_env_1 source_open_term_1 demand_rows source_input (erased_input 0)
    (save_extent failure) steps accept owner {law} record_checked record_erasure_wf).
  - intros extent sample. apply (record_inputs_related extent sample).
  - intros extent sample. exists (sample + sample). reflexivity.
Qed.

Theorem changing_the_old_nested_byte_preserves_lending_observations : forall failure steps accept,
  lending_execution_agrees
    (source_nested_lending initial_owner failure steps accept)
    (source_nested_lending changed_extent_owner failure steps accept).
Proof.
  intros failure steps accept.
  apply (checked_lending_reborrow_observations_agree _D 16 [DNat; DNat]
    source_open_env_1 source_open_term_1 demand_rows source_input (erased_input 0)
    steps accept _ _ {law} record_checked record_erasure_wf).
  - intros extent sample. apply (record_inputs_related extent sample).
  - intros extent sample. exists (sample + sample). reflexivity.
  - apply overwritten_extents_leave_related_owners.
  - reflexivity.
  - destruct (saved_extent_outcomes failure) as [left_outcome right_outcome].
    rewrite left_outcome, right_outcome.
    destruct failure; [reflexivity | exact I].
Qed.

Definition overlapping_steps := map (fun base => lending_step base None) [0; 2; 1].

Theorem nested_lending_reborrow_returns_the_restored_byte :
  let hit := erased_nested_lending initial_owner None overlapping_steps true in
  observe_lending_view hit = Some ((at_index 14, at_index 1, true, true, false), byte 15) /\\
  lending_owner hit = marked 1 (after_extent initial_owner) /\\
  lending_trace hit = extent_trace ++ mark_trace 0 1 /\\
  span_read (lending_owner hit) (at_index 2) = byte 6.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem nested_lending_failures_leave_only_executed_writes :
  erased_nested_lending initial_owner (Some 11) overlapping_steps true =
    {{| lending_owner := after_extent initial_owner; lending_trace := extent_trace;
       lending_result := LendingFailed 11 |}} /\\
  erased_nested_lending initial_owner None [lending_step 0 (Some 19); lending_step 2 None] true =
    {{| lending_owner := marked 1 (after_extent initial_owner); lending_trace := extent_trace ++ mark_trace 0 1;
       lending_result := LendingFailed 19 |}}.
Proof. vm_compute. split; reflexivity. Qed.

""" + _closed_assumption_script((
            "record_reborrow_preserves_execution_and_frame",
            "reborrow_reads_the_restored_write",
            "changed_type_only_value_has_the_same_observations",
            "a_changed_frame_byte_remains_observable_after_the_reborrow",
            "zero_use_argument_failure_skips_reborrow",
            "later_argument_failure_keeps_both_writebacks",
            "lending_loop_uses_the_same_view_and_frame_after_erasure",
            "changed_type_only_extent_preserves_lending_observations",
            "lending_loop_hit_returns_a_read_only_owner_view",
            "changed_retained_lending_sample_changes_the_returned_view",
            "lending_loop_exits_keep_only_the_executed_writebacks",
            "nested_lending_erasure_preserves_the_combined_trace_and_frame",
            "changing_the_old_nested_byte_preserves_lending_observations",
            "nested_lending_reborrow_returns_the_restored_byte",
            "nested_lending_failures_leave_only_executed_writes",
        ), report=f"{name}Assumptions"), encoding="utf-8")
        audit_jobs.append((proof, (f"{name}Assumptions.out",)))
    _audit_erasure_proofs_parallel(audit_jobs, compiler, batch)


def _q25cb_substitution_skipping_benchmark() -> None:
    """Verify zero-type-use skipping matches full substitution and measure deep telescope timing."""
    depth = 40
    entries = "; ".join(f"dependent_entry {k + 2} (IndexVar 0) [(0, 1)]" for k in range(depth))
    deep_type = " -> ".join(["Natural"] * depth)
    _ = deep_type
    # Build nested Pi type over Natural with zero occurrences of binder 1
    nested_pi = "Natural"
    for k in range(depth):
        nested_pi = f"Pi {k + 100} 1 (Vector (IndexVar 0)) ({nested_pi})"
    bench = f"""
From Stdlib Require Import List.
Require Import graded_pure graded_domains graded_cbv graded_type_irrelevance graded_erasure.
Import ListNotations GradedPure GradedErasure.

Definition deep_env : context :=
  [{entries}; natural_binding 0].
Definition deep_cod : ty := {nested_pi}.

Theorem q25cb_deep_skip_agrees :
  exists b,
    (type_demand ({{| binder := 1; annotation := Natural; type_uses := [] |}} :: deep_env) deep_cod = Some b) /\\
    (uses b 1 = 0) /\\
    (match apply_nat_spec deep_env 1 0 deep_cod [] (twice 0),
           apply_nat_skip deep_env 1 0 deep_cod [] (twice 0) with
     | Some r1, Some r2 =>
         (result_type r1 = result_type r2) /\\
         (computation_demand r1 = computation_demand r2) /\\
         same_demand (type_demand_row r1) (type_demand_row r2)
     | _, _ => False
     end).
Proof.
  eexists.
  split; [vm_compute; reflexivity |].
  split; [vm_compute; reflexivity |].
  exact (apply_nat_skip_agrees deep_env 1 0 deep_cod [] (twice 0)).
Qed.
"""
    compiler = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory(prefix="holdfast-q25cb-") as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_repo_units(
            TOOLS.parent,
            directory,
            ("graded_pure.v", "graded_domains.v", "graded_cbv.v",
             "graded_type_irrelevance.v", "graded_erasure.v"),
            compiler=compiler,
        )
        bench_file = directory / "Q25cbBench.v"
        bench_file.write_text(bench, encoding="utf-8")
        t0 = time.perf_counter_ns()
        res = rocq_cache.compile_cached_unit(
            directory,
            bench_file.name,
            compiler=compiler,
            timeout=60,
        )
        elapsed_ns = time.perf_counter_ns() - t0
        ensure(res.returncode == 0 and elapsed_ns > 0,
               f"Q25cb deep-telescope benchmark failed: {res.stderr}")


def cases() -> list[Case]:
    batch = rocq_cache.BatchChecker()

    @cache
    def preload_all_units() -> None:
        units: list[tuple[str, bytes]] = [("graded_cbv_span_carrier.v", _PRELUDE.encode("utf-8"))]
        units.extend((f"{name}.v", (TOOLS / "rocq" / f"{name}.v").read_bytes()) for name in _ALL_TRACKED_GRADED_UNITS)
        rocq_cache.materialize_units(batch.work_dir, units)

    def with_preload(fn: Callable[[], None]) -> None:
        preload_all_units()
        fn()

    proofs = [
        Case("graded structural and substitution metatheory",
             partial(with_preload, partial(_replay, "graded_metatheory", "GradedMetatheory", _METATHEORY_PROOFS,
                     ("graded_pure", "graded_domains"), batch=batch)),
             lane="toolchain"),
        Case("full GrTT explicit (s, r) core calculus",
             partial(with_preload, partial(_replay_grtt_core, batch=batch)),
             lane="toolchain"),
        Case("graded symbolic semiring polymorphism",
             partial(with_preload, partial(_replay, "graded_semiring", "GradedSemiring", _SEMIRING_PROOFS,
                     ("graded_pure", "graded_domains"), batch=batch)),
             lane="toolchain"),
        Case("graded combinator kernel soundness",
             partial(with_preload, partial(_replay, "graded_semiring", "CombinatorKernel", _COMBINATOR_KERNEL_PROOFS,
                     ("graded_pure", "graded_domains"), batch=batch)),
             lane="toolchain"),
        Case("graded erasure, non-interference, and Q25cb skipping",
             partial(with_preload, partial(_replay, "graded_erasure", "GradedErasure", _ERASURE_PROOFS,
                     ("graded_pure", "graded_domains", "graded_cbv", "graded_type_irrelevance"), batch=batch)),
             lane="toolchain"),
        Case("unified GradedCore soundness and checker completeness",
             partial(with_preload, partial(_replay, "graded_core", "GradedCore", _GRADED_CORE_PROOFS,
                     ("graded_pure", "graded_domains"), batch=batch)),
             lane="toolchain"),
        Case("unified GradedCore structural and substitution metatheory",
             partial(with_preload, partial(_replay_graded_core_metatheory, batch=batch)),
             lane="toolchain"),
        Case("unified GradedCore type substitution",
             partial(with_preload, partial(_replay, "graded_core_type_subst", "GradedCoreTypeSubst", _GRADED_CORE_TYPE_SUBST_PROOFS,
                     ("graded_pure", "graded_domains", "graded_core",
                      "graded_core_meta_base", "graded_core_meta_subst_helpers"), batch=batch)),
             lane="toolchain"),
        Case("unified GradedCore CBV erasure, non-interference, and Q25cb skipping",
             partial(with_preload, partial(_replay, "graded_core_erasure", "GradedCoreErasure", _GRADED_CORE_ERASURE_PROOFS,
                     _GRADED_CORE_ERASURE_DEPENDENCIES, batch=batch)),
             lane="toolchain"),
        Case("graded source evaluator and erasure agree through a higher-order box call",
             partial(with_preload, partial(_source_erasure_replay, batch=batch)),
             lane="toolchain"),
        Case("graded open erasure composes a box provider with an independent callback consumer",
             partial(with_preload, partial(_open_source_erasure_composition, batch=batch)),
             lane="toolchain"),
        Case("graded source evaluator and erasure agree for asymmetric record fields",
             partial(with_preload, partial(_asymmetric_record_erasure_replay, batch=batch)),
             lane="toolchain"),
        Case("graded source call-by-value erasure preserves effects and scoped restoration",
             partial(with_preload, partial(_source_cbv_erasure_replay, batch=batch)),
             lane="toolchain"),
        Case("graded source box erasure preserves scoped writeback, restoration, and failure",
             partial(with_preload, partial(_source_scoped_box_replay, batch=batch)),
             lane="toolchain"),
        Case("graded source record erasure preserves scoped writeback, restoration, and failure",
             partial(with_preload, partial(_source_scoped_record_replay, batch=batch)),
             lane="toolchain"),
        Case("graded source sum erasure preserves tags and scoped argument effects",
             partial(with_preload, partial(_source_scoped_sum_replay, batch=batch)),
             lane="toolchain"),
        Case("graded record erasure preserves nested reborrows and lending loop exits",
             partial(with_preload, partial(_source_scoped_record_reborrow_replay, batch=batch)),
             lane="toolchain"),
    ]
    return [
        *(replace(case, final_check=batch.verify_all) for case in proofs),
        Case("Q25cb zero-type-use substitution skipping on deep telescope",
             _q25cb_substitution_skipping_benchmark,
             lane="toolchain"),
    ]
