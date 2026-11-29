# SPDX-License-Identifier: Apache-2.0
"""Audit mechanized GrTT metatheory, symbolic semiring polymorphism, and erasure proofs."""

import json
import subprocess
import tempfile
import time
from functools import partial
from pathlib import Path
from typing import cast

from tests.harness import TOOLS, Case, ensure
from tests.test_holdfast_graded import _replay, _source_command
from toolchain import proofenv, rocq_cache, solver_ledger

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
    "core_source_erasure_sound",
    "core_source_sub_erasure_sound",
    "core_zero_var_non_interference",
    "core_cbv_erasure_sound",
    "core_skip_subst_agrees",
)
_GRADED_CORE_ERASURE_DEPENDENCIES = (
    "graded_pure", "graded_domains", "graded_core", "graded_core_source", "graded_core_metatheory",
)


def _replay_grtt_core(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    _replay(
        "graded_metatheory",
        "GradedMetatheory.GrttCore",
        _GRTT_CORE_PROOFS,
        ("graded_pure", "graded_domains"),
        batch=batch,
    )


def _source_erasure_replay() -> None:
    source = """module GradedSourceErasure;

record Box<T, grade q : NatExact>(T Value @ q);

definition Nat Run(Nat ignored @ NatExact(0), Nat seed @ NatExact(2)) =>
    ((Fn(Nat x @ NatExact(2)) -> Nat callback @ NatExact(1)) => callback(seed))(
        (Nat value @ NatExact(2)) =>
            match (Box<Nat, 2>(value)) as whole : Nat { Box(x) => x + x, }
    );
"""
    compiler = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory(prefix="holdfast-graded-source-erasure-") as temporary:
        directory = Path(temporary)
        rocq_cache.materialize_repo_units(
            TOOLS.parent, directory, (*_GRADED_CORE_ERASURE_DEPENDENCIES, "graded_core_erasure"),
            compiler=compiler,
        )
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
            replay = subprocess.run([*compiler, proof.name], cwd=directory, capture_output=True,
                                    text=True, encoding="utf-8", check=False, timeout=30)
            ensure(replay.returncode == 0, replay.stderr)
            assumptions = (directory / f"Assumptions{domain}.out").read_text(encoding="utf-8")
            solver_ledger.audit(assumptions, 1, proof.stem, ())
        rocq_cache.check_kernel(directory, ["NatExactReplay", "NatBoundReplay"])


def _asymmetric_record_erasure_replay() -> None:
    source = """module GradedRecordErasure;

record Tagged(Nat Hidden @ NatExact(0), Nat Kept @ NatExact(1));

definition Nat Read(Nat n @ NatExact(1)) =>
    match (Tagged(42, n)) as whole : Nat { Tagged(hidden, kept) => kept, };
"""
    compiler = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory(prefix="holdfast-graded-record-erasure-") as temporary:
        directory = Path(temporary)
        candidate = directory / "Candidate.hf"
        candidate.write_text(source, encoding="utf-8")
        status, output, error = _source_command(candidate, "Read")
        ensure(status == 0, error)
        certificate = cast("str", json.loads(output)["gallina"])
        candidate.write_text(source.replace("=> kept,", "=> kept + hidden,"), encoding="utf-8")
        status, _, error = _source_command(candidate, "Read")
        ensure(status != 0 and "computation demand (expected 0, got 1)" in error, error)

        rocq_cache.materialize_repo_units(
            TOOLS.parent, directory, (*_GRADED_CORE_ERASURE_DEPENDENCIES, "graded_core_erasure"),
            compiler=compiler,
        )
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
        replay = subprocess.run([*compiler, proof.name], cwd=directory, capture_output=True,
                                text=True, encoding="utf-8", check=False, timeout=30)
        ensure(replay.returncode == 0, replay.stderr)
        assumptions = (directory / "RecordAssumptions.out").read_text(encoding="utf-8")
        solver_ledger.audit(assumptions, 1, proof.stem, ())
        rocq_cache.check_kernel(directory, [proof.stem])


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
        res = subprocess.run([*compiler, bench_file.name], cwd=directory, capture_output=True,
                             text=True, encoding="utf-8", check=False, timeout=60)
        elapsed_ns = time.perf_counter_ns() - t0
        ensure(res.returncode == 0 and elapsed_ns > 0,
               f"Q25cb deep-telescope benchmark failed: {res.stderr}")


def cases() -> list[Case]:
    batch = rocq_cache.BatchChecker()
    return [
        Case("graded structural and substitution metatheory",
             partial(_replay, "graded_metatheory", "GradedMetatheory", _METATHEORY_PROOFS,
                     ("graded_pure", "graded_domains"), batch=batch),
             lane="toolchain"),
        Case("full GrTT explicit (s, r) core calculus", partial(_replay_grtt_core, batch=batch), lane="toolchain"),
        Case("graded symbolic semiring polymorphism",
             partial(_replay, "graded_semiring", "GradedSemiring", _SEMIRING_PROOFS,
                     ("graded_pure", "graded_domains"), batch=batch),
             lane="toolchain"),
        Case("graded combinator kernel soundness",
             partial(_replay, "graded_semiring", "CombinatorKernel", _COMBINATOR_KERNEL_PROOFS,
                     ("graded_pure", "graded_domains"), batch=batch),
             lane="toolchain"),
        Case("graded erasure, non-interference, and Q25cb skipping",
             partial(_replay, "graded_erasure", "GradedErasure", _ERASURE_PROOFS,
                     ("graded_pure", "graded_domains", "graded_cbv", "graded_type_irrelevance"), batch=batch),
             lane="toolchain"),
        Case("unified GradedCore soundness and checker completeness",
             partial(_replay, "graded_core", "GradedCore", _GRADED_CORE_PROOFS,
                     ("graded_pure", "graded_domains"), batch=batch),
             lane="toolchain"),
        Case("unified GradedCore structural and substitution metatheory",
             partial(_replay, "graded_core_metatheory", "GradedCoreMetatheory", _GRADED_CORE_METATHEORY_PROOFS,
                     ("graded_pure", "graded_domains", "graded_core"), batch=batch),
             lane="toolchain"),
        Case("unified GradedCore type substitution",
             partial(_replay, "graded_core_type_subst", "GradedCoreTypeSubst", _GRADED_CORE_TYPE_SUBST_PROOFS,
                     ("graded_pure", "graded_domains", "graded_core", "graded_core_metatheory"), batch=batch),
             lane="toolchain"),
        Case("unified GradedCore CBV erasure, non-interference, and Q25cb skipping",
             partial(_replay, "graded_core_erasure", "GradedCoreErasure", _GRADED_CORE_ERASURE_PROOFS,
                     _GRADED_CORE_ERASURE_DEPENDENCIES, batch=batch),
             lane="toolchain"),
        Case("graded source evaluator and erasure agree through a higher-order box call",
             _source_erasure_replay,
             lane="toolchain"),
        Case("graded source evaluator and erasure agree for asymmetric record fields",
             _asymmetric_record_erasure_replay,
             lane="toolchain"),
        Case("kernel check metatheory, semiring, and erasure proofs with rocqchk",
             batch.verify_all,
             lane="toolchain"),
        Case("Q25cb zero-type-use substitution skipping on deep telescope",
             _q25cb_substitution_skipping_benchmark,
             lane="toolchain"),
    ]
