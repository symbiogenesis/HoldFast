# SPDX-License-Identifier: Apache-2.0
"""Tests for independent minimal-CIC second proof checker and dual-kernel verification (Q25ew)."""

from __future__ import annotations

import json
import subprocess
import tempfile
from collections.abc import Iterator
from concurrent.futures import CancelledError, ProcessPoolExecutor
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from typing import cast
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import minicic_core, minicic_witness, proofenv, rocq_cache, solver_ledger
from toolchain.cli import holdfast_parser as cli
from toolchain.hashing import file_sha256, sha256_bytes
from toolchain.minicic_checker import (
    MAX_MEMO_ENTRIES,
    App,
    Const,
    Ctor,
    CtorDecl,
    DefDecl,
    ExhaustedError,
    Fix,
    Ind,
    InductiveDecl,
    Lam,
    LetIn,
    Match,
    MatchBranch,
    MiniCicEnv,
    MiniCicError,
    MiniCicWork,
    Prod,
    PropSort,
    Rel,
    ShadowError,
    TypeSort,
    _BodyResult,
    _check_bundle,
    _GallinaKernelModuleParser,
    _Memo,
    check_fix_guard,
    check_gallina_package,
    convertible,
    parse_and_check_gallina,
    whnf,
)

INDEPENDENT_CASES = True

_MINICIC_SPEC_PROOFS = (
    "no_type_in_type",
    "prod_sort_predicative",
    "prod_prop_impredicative",
    "positive_rec_arg_accepted",
    "strict_positivity_rejects_negative_rec",
    "strict_positivity_rejects_nested_negative",
    "large_inductive_rejected",
    "prop_or_elim_to_type_rejected",
    "prop_false_elim_to_type_allowed",
    "prop_eq_elim_to_type_allowed",
    "fix_wrong_arg_rejected",
)

_DUAL_CHECK_GALLINA = """(* SPDX-License-Identifier: Apache-2.0 *)
Module DualKernelCorpus.

Inductive mybool : Type :=
| mytrue : mybool
| myfalse : mybool.

Inductive mynat : Type :=
| myO : mynat
| myS (n : mynat) : mynat.

Inductive mypair (A : Type) (B : Type) : Type :=
| mkpair (fst : A) (snd : B) : mypair A B.

Inductive mybot : Prop :=.

Inductive myor (P : Prop) (Q : Prop) : Prop :=
| myinl (p : P) : myor P Q
| myinr (q : Q) : myor P Q.

Inductive myeq (A : Type) (x : A) : A -> Prop :=
| myrefl : myeq A x x.

Definition id_poly : forall (A : Type), A -> A :=
  fun (A : Type) (x : A) => x.

Definition bool_neg (b : mybool) : mybool :=
  match b return mybool with
  | mytrue => myfalse
  | myfalse => mytrue
  end.

Definition bool_neg_swapped (b : mybool) : mybool :=
  match b return mybool with
  | myfalse => mytrue
  | mytrue => myfalse
  end.

Definition pair_fst (A : Type) (B : Type) (p : mypair A B) : A :=
  match p return A with
  | mkpair _ _ a b => a
  end.

Definition pair_snd (A : Type) (B : Type) (p : mypair A B) : B :=
  match p return B with
  | mkpair _ _ a b => b
  end.

Definition bot_elim (A : Type) (e : mybot) : A :=
  match e return A with
  end.

Fixpoint myadd (a : mynat) (b : mynat) : mynat :=
  match a return mynat with
  | myO => b
  | myS k => myS (myadd k b)
  end.

Fixpoint add_right (a : mynat) (b : mynat) {struct b} : mynat :=
  match b return mynat with
  | myO => a
  | myS k => myS (add_right a k)
  end.

Lemma id_poly_twice_eq : forall (x : mybool),
  myeq mybool (id_poly mybool (id_poly mybool x)) x.
Proof.
  exact (fun (x : mybool) => myrefl mybool x).
Qed.

Lemma neg_true_is_false :
  myeq mybool (bool_neg mytrue) myfalse.
Proof.
  exact (myrefl mybool myfalse).
Qed.

Lemma neg_swapped_true_is_false :
  myeq mybool (bool_neg_swapped mytrue) myfalse.
Proof.
  exact (myrefl mybool myfalse).
Qed.

Lemma pair_fst_eq :
  myeq mybool (pair_fst mybool mynat (mkpair mybool mynat mytrue myO)) mytrue.
Proof.
  exact (myrefl mybool mytrue).
Qed.

Lemma pair_snd_eq :
  myeq mynat (pair_snd mybool mynat (mkpair mybool mynat mytrue (myS myO))) (myS myO).
Proof.
  exact (myrefl mynat (myS myO)).
Qed.

Lemma add_one_two_eq :
  myeq mynat (myadd (myS myO) (myS (myS myO))) (myS (myS (myS myO))).
Proof.
  exact (myrefl mynat (myS (myS (myS myO)))).
Qed.

Lemma partial_add_right_eq :
  myeq mynat
    ((let add_one : mynat -> mynat := add_right (myS myO) in add_one) (myS (myS myO)))
    (myS (myS (myS myO))).
Proof.
  exact (myrefl mynat (myS (myS (myS myO)))).
Qed.

End DualKernelCorpus.
"""

_PACKAGE_UNITS = {
    "Base": b"""Inductive count : Type := zero : count | step (n : count) : count.
Inductive same (A : Type) (x : A) : A -> Prop := refl : same A x x.
Definition seed : count := zero.
""",
    "Shift": b"""Require Base.
Definition seed : Base.count := Base.step Base.seed.
""",
    "Consumer": b"""Require Import Base Shift.
Definition updated : count := Shift.seed.
Lemma updated_is_step : same count updated (step Base.seed).
Proof.
  exact (refl count (step Base.seed)).
Qed.
""",
}


def _run_cli(argv: list[str]) -> tuple[int, dict[str, object]]:
    buf = StringIO()
    with redirect_stdout(buf):
        code = cli.main(argv)
    payload = json.loads(buf.getvalue())
    if not isinstance(payload, dict):
        raise TypeError(f"expected JSON object from CLI {argv}")
    return code, cast("dict[str, object]", payload)


def _rocq_minicic_spec_proofs() -> None:
    rocq_source = (TOOLS / "rocq" / "minicic_spec.v").read_text(encoding="utf-8")
    ensure(not solver_ledger.ledger(rocq_source), "minicic_spec.v must declare zero axioms")

    compiler = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory(prefix="holdfast-minicic-core-") as core:
        checked = minicic_core.replay(Path(core), maps=False)
        ensure(not checked["assumptions"], "verified proof fragment introduced assumptions")
        support = TOOLS / "toolchain" / "MapKernel.v"
        transcript, names, symbols = minicic_core._fusion_runs(support.read_bytes())
        ensure(checked["fusion"] == {
            "kernel_sha256": file_sha256(support),
            "checker_sha256": file_sha256(TOOLS / "toolchain" / "minicic_checker.py"),
            "witness_sha256": sha256_bytes(transcript.encode("utf-8")),
            "symbols": symbols,
            "checks": names,
        }, "fusion report lost the executable or inputs")
        ensure(len(names) == 7 and len(symbols) == len(set(symbols.values())), "missing replay or collapsed names")
        worker_script, worker_names = minicic_core._ordered_runs()
        ensure(checked["ordered_workers"] == {
            "witness_sha256": sha256_bytes(worker_script.encode("utf-8")),
            "checks": worker_names,
            "producer_sha256": file_sha256(Path(minicic_core.__file__)),
        } and len(worker_names) == 3, "worker transcript was not bound to the checker trial")
        arithmetic, controls, report = minicic_witness.arithmetic_runs(support.read_bytes(), [], [])
        ensure(checked["arithmetic"] == report and len(controls) == 9,
               "missing operator, fuel, alias, layout or scope controls")
        for label, before, after in (
            ("sum", "= Some t2.", "= Some t1."),
            ("fuel", "+ 364)", "+ 363)"),
            ("alias", "(14,(Family 0),(Apply (Construct 0 1) (Construct 0 0)),false)",
             "(14,(Family 0),(Construct 0 0),false)"),
            ("helper", "(Recursive 11 0 ", "(Recursive 11 1 "),
        ):
            ensure(before in arithmetic, f"missing {label} arithmetic control")
            path = Path(core) / f"ChangedArithmetic_{label}.v"
            altered = ("From Stdlib Require Import Lists.List. Require Import minicic_core minicic_arithmetic.\n"
                       "Import MiniCore ListNotations.\n" + arithmetic.replace(before, after, 1))
            path.write_text(altered, encoding="utf-8")
            refused = rocq_cache.compile_minicic_unit(compiler, Path(core), path.name)
            ensure(refused.returncode == 1 and "Unable to unify" in refused.stderr,
                   f"{label} survived arithmetic replay: {refused.stderr}")
        # Mutate the retained result alone. Identical inputs must reconstruct
        # the original branch arity, remaining fuel and lift depth in Rocq.
        script = (Path(core) / "AuditMiniCore.v").read_text(encoding="utf-8")
        prefix, body = script.split("Definition expected := ", 1)
        for label, before, after in (
            ("arity", "(Arm 2 ", "(Arm 1 "),
            ("fuel", "(expected, skipn 2 args, 2)", "(expected, skipn 2 args, 3)"),
            ("depth", "Some (5, ", "Some (4, "),
            ("job", "(job 1, Result [", "(job 0, Result ["),
            ("work", "(job 2, Result [0;", "(job 2, Result [1;"),
            ("generation", "replies := [(17,", "replies := [(16,"),
        ):
            ensure(before in body, f"missing {label} control")
            altered = prefix + "Definition expected := " + body.replace(before, after, 1)
            path = Path(core) / f"Changed_{label}.v"
            path.write_text(altered, encoding="utf-8")
            refused = rocq_cache.compile_minicic_unit(compiler, Path(core), path.name)
            ensure(refused.returncode == 1 and "Unable to unify" in refused.stderr,
                   f"{label} did not fail on the checked equality: {refused.stderr}")

    with tempfile.TemporaryDirectory(prefix="holdfast-minicic-spec-") as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(
            directory,
            [("minicic_spec.v", rocq_source.encode("utf-8"))],
            compiler=compiler,
        )
        audit_file = directory / "AuditMiniCicSpec.v"
        audit_lines = ["Require Import minicic_spec."]
        audit_lines.extend(f"Print Assumptions MiniCicSpec.{name}." for name in _MINICIC_SPEC_PROOFS)
        audit_file.write_text("\n".join(audit_lines) + "\n", encoding="utf-8")
        report = subprocess.run(
            [*compiler, audit_file.name],
            cwd=directory,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=True,
            timeout=180,
        )
        solver_ledger.audit(report.stdout, len(_MINICIC_SPEC_PROOFS), "MiniCicSpec", ())
        reported_axioms = rocq_cache.check_kernel(directory, ["minicic_spec"])
        ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _dual_kernel_rocq_and_minicic_agreement() -> None:
    # 1. Check in our completely independent second kernel (minicic_checker.py)
    verdict = parse_and_check_gallina(_DUAL_CHECK_GALLINA)
    ensure(verdict.accepted, f"independent minimal-CIC kernel rejected valid module: {verdict.error}")
    ensure(not verdict.assumptions, "independent kernel must report zero assumptions")
    ensure("Definition:id_poly" in verdict.checked_declarations, "missing id_poly verdict")

    # 2. Check the EXACT byte-for-byte same file in Rocq + Print Assumptions + rocqchk
    solver_ledger.check_kernel_profile(_DUAL_CHECK_GALLINA)
    compiler = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory(prefix="holdfast-dual-check-") as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(
            directory,
            [("dual_corpus.v", _DUAL_CHECK_GALLINA.encode("utf-8"))],
            compiler=compiler,
        )
        audit_file = directory / "AuditDual.v"
        audit_file.write_text(
            "Require Import dual_corpus.\n"
            "Print Assumptions DualKernelCorpus.id_poly_twice_eq.\n"
            "Print Assumptions DualKernelCorpus.neg_true_is_false.\n"
            "Print Assumptions DualKernelCorpus.neg_swapped_true_is_false.\n"
            "Print Assumptions DualKernelCorpus.pair_fst_eq.\n"
            "Print Assumptions DualKernelCorpus.pair_snd_eq.\n"
            "Print Assumptions DualKernelCorpus.add_one_two_eq.\n"
            "Print Assumptions DualKernelCorpus.partial_add_right_eq.\n",
            encoding="utf-8",
        )
        report = subprocess.run(
            [*compiler, audit_file.name],
            cwd=directory,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=True,
            timeout=180,
        )
        solver_ledger.audit(report.stdout, 7, "DualKernelCorpus", ())
        reported_axioms = rocq_cache.check_kernel(directory, ["dual_corpus"])
        ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _structural_guard_traversal() -> None:
    env = MiniCicEnv()
    nat = Ind("nat")
    # Under one more binder the recursive function and its strict subterm move to 3 and 1.
    call = App(Rel(3), Rel(1))
    for binder in (Prod("x", nat, call), Lam("x", nat, call), LetIn("x", Rel(0), nat, call), Fix("g", 0, nat, call)):
        check_fix_guard(env, binder, fix_rel=2, rec_arg=0, rec_ind="nat", rec_roots={1}, strict_subterms={0})

    bare = Rel(2)
    loop = App(bare, Rel(1))
    for term, reason in (
        (Prod("x", bare, nat), "bare unapplied"),
        (Lam("x", nat, Rel(3)), "bare unapplied"),
        (Fix("g", 0, bare, nat), "bare unapplied"),
        (LetIn("x", bare, loop, nat), "bare unapplied"),
        (LetIn("x", Rel(0), loop, nat), "strict structural subterm"),
        (App(App(Lam("x", nat, Rel(3)), loop), nat), "bare unapplied"),
        (App(App(Const("f"), loop), bare), "strict structural subterm"),
        (App(App(bare, Rel(0)), loop), "strict structural subterm"),
    ):
        with raises(MiniCicError) as refused:
            check_fix_guard(env, term, fix_rel=2, rec_arg=0, rec_ind="nat", rec_roots={1}, strict_subterms={0})
        ensure(reason in str(refused.exception), f"wrong first guard refusal for {term}")


def _kernel_ast_and_soundness_refusals() -> None:
    # 1. Universe cycle / Type : Type refused
    env = MiniCicEnv()
    bad_univ = DefDecl("loop_univ", TypeSort(0), TypeSort(0))
    raised_univ = False
    try:
        env.add_definition(bad_univ)
    except MiniCicError:
        raised_univ = True
    ensure(raised_univ, "kernel must reject Type(0) : Type(0)")

    # 2. Non-positive inductive Bad := mk : (Bad -> False) -> Bad refused
    env.add_inductive(InductiveDecl("False", 0, PropSort(), ()))
    bad_ind = InductiveDecl(
        name="Bad",
        param_count=0,
        arity=PropSort(),
        ctors=(CtorDecl("mkBad", Prod("_", Prod("_", Ind("Bad"), Ind("False")), Ind("Bad")), 0),),
    )
    raised_pos = False
    try:
        env.add_inductive(bad_ind)
    except MiniCicError as exc:
        raised_pos = "positivity" in str(exc)
    ensure(raised_pos, "kernel must reject non-positive inductive Bad")

    # 3. Valid nat + structural Fixpoint add_nat accepted; unguarded non-terminating Fix refused
    env.add_inductive(
        InductiveDecl(
            name="nat",
            param_count=0,
            arity=TypeSort(0),
            ctors=(
                CtorDecl("O", Ind("nat"), 0),
                CtorDecl("S", Prod("n", Ind("nat"), Ind("nat")), 1),
            ),
        )
    )
    bad_fix = DefDecl(
        name="spin",
        ty=Prod("n", Ind("nat"), Ind("nat")),
        body=Fix(
            "spin_rec",
            0,
            Prod("n", Ind("nat"), Ind("nat")),
            Lam("n", Ind("nat"), App(Rel(1), Rel(0))),  # spin_rec n -- non-decreasing!
        ),
    )
    raised_guard = False
    try:
        env.add_definition(bad_fix)
    except MiniCicError as exc:
        raised_guard = "structural subterm" in str(exc) or "guard" in str(exc)
    ensure(raised_guard, "kernel must reject unguarded non-decreasing Fixpoint")

    # 4. Forbidden minimal-CIC constructs (SProp, CoFixpoint, Admitted, Axiom) refused cleanly
    for snippet in (
        "Inductive S : SProp := s_intro : S.",
        "CoInductive Stream : Type0 := Cons : nat -> Stream -> Stream.",
        "Lemma cheat : Prop. Admitted.",
        "Axiom nope : forall P : Prop, P.",
    ):
        v = parse_and_check_gallina(snippet)
        ensure(not v.accepted, f"profile gate must refuse: {snippet}")

    # 5. Dependent match motive & Fix evaluation sanity
    valid_add = DefDecl(
        name="is_zero",
        ty=Prod("n", Ind("nat"), Ind("nat")),
        body=Lam(
            "n",
            Ind("nat"),
            App(
                Lam("x", Ind("nat"), Ctor("nat", 0)),
                Rel(0),
            ),
        ),
    )
    env.add_definition(valid_add)
    app_ok = DefDecl("test_zero", Ind("nat"), App(Const("is_zero"), Ctor("nat", 0)))
    env.add_definition(app_ok)
    with raises(MiniCicError) as exhausted_normalization:
        whnf(env, Const("test_zero"), fuel=1)
    ensure("normalization fuel exhausted" in str(exhausted_normalization.exception),
           "normalization must report exhaustion instead of returning a partially reduced term")
    with raises(MiniCicError) as exhausted_conversion:
        convertible(env, Const("test_zero"), Ctor("nat", 0), fuel=0)
    ensure("conversion fuel exhausted" in str(exhausted_conversion.exception),
           "conversion must report exhaustion instead of claiming the terms differ")
    ensure(convertible(env, Const("test_zero"), Ctor("nat", 0)),
           "conversion with sufficient fuel must still agree")

    # 6. Adversarial soundness exploit refusals (former bugs 1-5)
    exploit_cases = (
        # (a) Multi-arg pair binder order must NOT swap fst/snd
        (
            "wrong pair_fst projection",
            _DUAL_CHECK_GALLINA
            + "\nLemma bad_fst : myeq mybool (pair_fst mybool mynat (mkpair mybool mynat mytrue myO)) myfalse.\n"
            + "Proof.\n  exact (myrefl mybool myfalse).\nQed.\n",
        ),
        # (b) Fixpoint decreasing on arg 1 while struct arg 0 stays constant `n`
        (
            "fixpoint decreasing on wrong argument",
            "Inductive nat : Type := O : nat | S (n : nat) : nat.\n"
            "Fixpoint loop_wrong (n : nat) (m : nat) {struct n} : nat :=\n"
            "  match m return nat with\n"
            "  | O => O\n"
            "  | S k => loop_wrong n k\n"
            "  end.\n",
        ),
        # (c) Duplicate match branch
        (
            "duplicate match branch",
            "Inductive bool : Type := true : bool | false : bool.\n"
            "Definition dup (b : bool) : bool :=\n"
            "  match b return bool with\n"
            "  | true => false\n"
            "  | true => true\n"
            "  end.\n",
        ),
        # (d) Large inductive Type0 inside Type0
        (
            "impredicative large inductive Box : Type0",
            "Inductive Box : Type 0 := mkBox (X : Type 0) : Box.\n",
        ),
        # (e) Large elimination of multi-constructor Prop `myor` into Type
        (
            "informative Prop large elimination",
            "Inductive mybool : Type := mytrue : mybool | myfalse : mybool.\n"
            "Inductive myor (P : Prop) (Q : Prop) : Prop := myinl (p : P) : myor P Q | myinr (q : Q) : myor P Q.\n"
            "Definition bad_or (P : Prop) (Q : Prop) (h : myor P Q) : mybool :=\n"
            "  match h return mybool with\n"
            "  | myinl _ _ p => mytrue\n"
            "  | myinr _ _ q => myfalse\n"
            "  end.\n",
        ),
        # (f) Negative occurrence hidden behind transparent Definition
        (
            "hidden negative occurrence via delta expansion",
            "Inductive myfalse : Prop :=.\n"
            "Definition Neg (X : Type) : Type := X -> myfalse.\n"
            "Inductive BadHidden : Type := mkBadHidden (f : Neg BadHidden) : BadHidden.\n",
        ),
    )
    for label, bad_src in exploit_cases:
        verdict = parse_and_check_gallina(bad_src)
        ensure(not verdict.accepted, f"adversarial exploit must be refused ({label})")


def _parsed_match_and_fix_binders() -> None:
    declarations = """
Inductive B : Type := yes : B | no : B.
Inductive Box : Type := mk (v : B) : Box.
Inductive Wrap (A : Type) : Type := wrap (v : A) : Wrap A.
"""
    for invalid in (
        "Definition bad (b : Box) : B := match b return B with | mk yes => yes end.",
        "Definition bad : B := match yes return (fun (x : B) => B) with | yes => no | no => yes end.",
        "Definition bad (b : Wrap B) : B := match b return B with | wrap B x => x end.",
    ):
        ensure(parse_and_check_gallina(declarations + invalid).status != "accepted", invalid)
    valid = """
Definition un (b : Wrap B) : B := match b as z return B with | wrap _ x => x end.
Fixpoint ok (n : B) (P : Prop) (x : P) {struct n} : P := x.
"""
    verdict = parse_and_check_gallina(declarations + valid)
    ensure(verdict.status == "accepted", verdict.error)


def _conversion_scope() -> None:
    env = MiniCicEnv()
    target = PropSort()
    alias = Const("T")
    env.add_definition(DefDecl(alias.name, TypeSort(0), target))
    cache = _Memo()
    with patch.object(env, "_memo", cache):
        ensure(convertible(env, alias, target), "transparent alias failed to reduce")
        ensure(convertible(env, alias, target) and cache.hits == 1, "missing conversion reuse")
        ensure(whnf(env, alias) == target and cache.hits == 2, "missing reduction reuse")
        other = TypeSort(0)
        ensure(not convertible(env, alias, other), "inequality was lost")
        hits = cache.hits
        ensure(not convertible(env, alias, other) and cache.hits == hits + 1, "missing negative decision")
        before = (dict(cache.reductions), dict(cache.conversions))
        with raises(ExhaustedError):
            convertible(env, alias, target, fuel=1)
        ensure((cache.reductions, cache.conversions) == before, "exhaustion polluted the cache")
    env.defs[alias.name] = DefDecl(alias.name, TypeSort(0), target, opaque=True)
    ensure(not convertible(env, alias, target), "opaque definition inherited an earlier reduction")
    with raises(MiniCicError):
        env.add_definition(DefDecl("bad", alias, target))
    ensure(env._memo is None and not env.contains("bad"), "failed check leaked a cache or declaration")


def _beta_fusion() -> None:
    ty = PropSort()
    select = Lam("x", ty, Lam("y", ty, Lam("z", ty, Rel(2))))
    partial = App(App(select, Rel(3)), Rel(1))
    identity = Lam("i", ty, Rel(0))
    over = App(App(App(App(select, identity), Rel(2)), Rel(3)), Rel(4))
    for term, expected, required in (
        (partial, Lam("z", ty, Rel(4)), 3),
        (App(partial, Rel(0)), Rel(3), 4),
        (over, Rel(4), 5),
    ):
        for fuel in range(required + 2):
            ordinary, fast, shadow = MiniCicEnv(reference=True), MiniCicEnv(), MiniCicEnv(shadow=True)
            for env in (ordinary, fast, shadow):
                if fuel < required:
                    with raises(ExhaustedError):
                        whnf(env, term, fuel)
                else:
                    ensure(whnf(env, term, fuel) == expected, f"wrong application result for {term}")
            ensure(ordinary.work.beta_fusions == 0, "ordinary reduction used a fused substitution")
            if fuel >= required:
                ensure(fast.work.beta_fusions == shadow.work.beta_fusions == 1
                       and fast.work.reduction_steps < ordinary.work.reduction_steps, "missed a beta fusion")

    def indices(depth: int) -> App:
        # Mention a local, both removed binders and one more distant free variable.
        return App(App(Rel(depth - 1), Rel(depth)), App(Rel(depth + 1), Rel(depth + 2)))

    branch = MatchBranch(2, indices(5))
    choice = Match("n", indices(3), indices(3), (MatchBranch(0, indices(3)), branch))
    fix = Fix("f", 0, indices(2), choice)
    local = LetIn("v", indices(1), indices(1), fix)
    body = Prod("p", App(Rel(1), Rel(0)), local)
    under = App(App(Lam("x", ty, Lam("y", ty, body)), Rel(2)), App(Rel(0), Rel(1)))
    expected_body = whnf(MiniCicEnv(reference=True), under)
    ensure(whnf(MiniCicEnv(), under) == whnf(MiniCicEnv(shadow=True), under) == expected_body,
           "substitution crossed a local or captured a free index")
    repeated = Lam("z", ty, App(App(Rel(1), Rel(1)), Lam("w", ty, Rel(2))))
    applied = App(App(Lam("x", ty, Lam("y", ty, repeated)), Rel(0)), App(Rel(1), Rel(2)))
    reduced = whnf(MiniCicEnv(), applied)
    ensure(reduced == whnf(MiniCicEnv(reference=True), applied), "reused a lift at the wrong depth")
    ensure(isinstance(reduced, Lam) and isinstance(reduced.body, App) and isinstance(reduced.body.fn, App)
           and reduced.body.fn.fn is reduced.body.fn.arg, "duplicated the argument at every occurrence")
    with patch("toolchain.minicic_checker._instantiate", return_value=Rel(99)), raises(ShadowError) as mismatch:
        whnf(MiniCicEnv(shadow=True), under)
    ensure("beta fusion" in str(mismatch.exception), "a fused substitution mismatch lost its site")
    with patch("toolchain.minicic_checker._instantiate", side_effect=MiniCicError("bad shortcut")), raises(ShadowError):
        whnf(MiniCicEnv(shadow=True), under)
    support = (TOOLS / "toolchain" / "MapKernel.v").read_bytes()
    with patch("toolchain.minicic_checker._fused_beta", return_value=(Rel(31), 2)), raises(ValueError) as bad:
        minicic_core._fusion_runs(support)
    ensure("beta agreement failed at scope" in str(bad.exception), "changed executable result survived replay")


def _memo_capacity() -> None:
    for invalid in (-1, MAX_MEMO_ENTRIES + 1, True):
        with raises(ValueError):
            MiniCicEnv(memo_limit=invalid)
    target, other = PropSort(), TypeSort(0)
    for limit in (1, MAX_MEMO_ENTRIES):
        env = MiniCicEnv(memo_limit=limit, shadow=True)
        env.add_definition(DefDecl("T", other, target))
        cache = _Memo()
        with patch.object(env, "_memo", cache):
            for generation in range(2):
                for size in range(1, limit + 1):
                    ensure(convertible(env, Const("T"), target), "lost a positive comparison")
                    ensure(len(cache.reductions) == len(cache.conversions) == size, "wrong live table sizes")
                work = env.work
                ensure(work.reduction_peak == work.conversion_peak == limit, "wrong memo peaks")
                ensure(work.reduction_resets == work.conversion_resets == generation, "premature reset")
                ensure(work.reduction_bypasses == work.conversion_bypasses == 0, "premature bypass")
                with raises(ExhaustedError):
                    convertible(env, Const("T"), target, fuel=1)
                ensure(work.reduction_resets == work.conversion_resets == generation, "exhaustion reset a table")
            hits = cache.hits
            latest = next(iter(cache.conversions.values()))[0]
            wrong = Const("T")
            for _ in range(2):
                ensure(not convertible(env, wrong, other), "bypass lost a negative comparison")
                ensure(convertible(env, latest, target) and whnf(env, latest) == target, "second table lost a hit")
            ensure(cache.hits == hits + 4, "a bypass replaced an entry")
            ensure(env.work.reduction_resets == env.work.conversion_resets == 1, "repeated table reset")
            ensure(env.work.reduction_bypasses == env.work.conversion_bypasses == 2, "missed a bypass")


def _work_counts() -> None:
    # Distinct binder domains create four separate misses in each definition.
    source = """Inductive n : Type := z : n | s (x : n) : n.
Definition A : Type := n.
Definition copy (x : A) (y : A) (k : A) (p : A) : A := x.
Definition result : A := copy z (s z) z z.
Definition next : A := copy z (s z) z z.
"""
    for program, bodies in ((source, 2), (source.replace("z z.", "z Prop."), 1)):
        units = {"Main": program.encode()}
        baseline = check_gallina_package("Main", units, reference=True)
        ensure(baseline.accepted == (bodies == 2) and baseline.work.conversion_steps == 4 * bodies,
               f"unexpected reference work: {baseline}")
        ensure(baseline.work.reduction_peak == baseline.work.conversion_peak == 0, "reference used a table")
        for limit in (0, 1, 3, 4, 5):
            serial = check_gallina_package("Main", units, memo_limit=limit)
            shadow = check_gallina_package("Main", units, memo_limit=limit, shadow=True)
            ensure(serial == shadow == baseline and serial.work == shadow.work, "shadow or verdict drift")
            work = serial.work
            ensure(work.reduction_steps > 0 and work.conversion_steps == 4 * bodies, "lost refusal work")
            ensure(work.reduction_peak == work.conversion_peak == min(limit, 4), "unstable peak")
            ensure(work.reduction_resets == work.conversion_resets == (bodies if 0 < limit < 4 else 0),
                   "limit did not reset independently for each body")
            ensure(work.reduction_bypasses == work.conversion_bypasses == bodies * max(0, 4 - 2 * limit),
                   "wrong bypass count")
        serial = parse_and_check_gallina(program, memo_limit=1)
        parallel = parse_and_check_gallina(program, memo_limit=1, jobs=2)
        ensure(parallel == serial and parallel.work == serial.work and parallel.parallel_bodies == bodies,
               "workers lost or double-counted the serial prefix through the first failure")


def _package_scope_and_identity() -> None:
    verdict = check_gallina_package("Consumer", _PACKAGE_UNITS)
    ensure(verdict.accepted, verdict.error)
    ensure(verdict.checked_units == ("Base", "Shift", "Consumer"), f"wrong closure: {verdict.checked_units}")
    ensure("Definition:Consumer.updated_is_step" in verdict.checked_declarations, "missing consumer lemma")
    edited = {**_PACKAGE_UNITS, "Base": b"(* same declarations; new bytes *)\n" + _PACKAGE_UNITS["Base"]}
    changed = check_gallina_package("Consumer", edited)
    ensure(changed.accepted and changed.checked_declarations == verdict.checked_declarations, changed.error)
    ensure(changed.digest_sha256 != verdict.digest_sha256, "package digest lost exact input bytes")

    for units, expected in (
        ({"Consumer": _PACKAGE_UNITS["Consumer"], "Base": _PACKAGE_UNITS["Base"]}, "missing Gallina unit 'Shift'"),
        ({**_PACKAGE_UNITS, "Unused": b"Definition unused : Type := Prop."}, "unreachable Gallina units: Unused"),
        ({**_PACKAGE_UNITS, "Base": b"Require Consumer.\n" + _PACKAGE_UNITS["Base"]}, "cyclic Gallina dependency"),
        ({**_PACKAGE_UNITS, "Consumer": _PACKAGE_UNITS["Consumer"].replace(b"Require Import Base Shift.",
                                                                           b"Require Import Shift.")},
         "unbound identifier 'count'"),
        ({**_PACKAGE_UNITS, "Shift": _PACKAGE_UNITS["Shift"].replace(b"Base.step Base.seed", b"Base.seed")},
         "type mismatch"),
        ({**_PACKAGE_UNITS, "Shift": (b"Require Base.\nLemma seed : Base.count.\n"
                                     b"Proof. exact (Base.step Base.seed). Qed.\n")}, "type mismatch"),
        ({**_PACKAGE_UNITS, "Shift": _PACKAGE_UNITS["Shift"] + b"Axiom Unproved : Base.count."},
         "unledgered assumption"),
    ):
        refused = check_gallina_package("Consumer", units)
        ensure(not refused.accepted and expected in refused.error, f"expected {expected}: {refused}")

    for source, expected in (
        ("Module Local. Definition value : Type := Prop. End Local. Definition leak : Type := value.",
         "unbound identifier 'value'"),
        ("Module Local. End Other.", "expected 'Local'"),
        ("Definition value : Type := Prop. (* unfinished", "unterminated comment"),
    ):
        refused = parse_and_check_gallina(source)
        ensure(not refused.accepted and expected in refused.error, f"expected {expected}: {refused}")


def _worker_equivalence() -> None:
    source = """Inductive n : Type := z : n | s (x : n) : n.
Definition first : n := s z.
Definition second : n := z.
Definition third : n := first.
Lemma copy : n. Proof. exact second. Qed.
Definition use : n := copy.
"""
    reference = parse_and_check_gallina(source, reference=True)
    ensure(reference.accepted, reference.error)
    parallel = parse_and_check_gallina(source, jobs=2)
    ensure(reference == parallel and parallel.parallel_bodies == 4, "parallel join changed source order")
    for bad in (
        source.replace("s z.", "Prop.").replace("third : n := first", "third : n := absent"),
        source.replace("second : n := z", "second : n := Prop"),
        source.replace("second : n", "first : n"),
        source.replace("second : n := z", "second : n := third"),
        source.replace("Definition second : n := z.", "Fixpoint loop (x : n) : n := loop x."),
    ):
        serial = parse_and_check_gallina(bad, reference=True)
        ensure(serial.status == "rejected" and not serial.digest_sha256, f"invalid serial control: {serial}")
        ensure(parse_and_check_gallina(bad, jobs=2) == serial, f"worker diagnostic changed: {serial}")

    # A diamond allows both siblings to see the base, but not each other.
    units = {
        "Base": _PACKAGE_UNITS["Base"],
        "Left": b"Require Base. Definition a : Base.count := Base.zero. Definition b : Base.count := Base.seed.",
        "Right": b"Require Base. Definition a : Base.count := Base.seed.",
        "Root": b"Require Base Left Right. Definition l : Base.count := Left.b. Definition r : Base.count := Right.a.",
    }
    baseline = check_gallina_package("Root", units, reference=True)
    ensure(baseline.accepted, baseline.error)
    ensure(check_gallina_package("Root", units, jobs=3) == baseline, "parallel package identity changed")
    units["Right"] = units["Right"].replace(b"Base.seed", b"Left.a")
    refused = check_gallina_package("Root", units, jobs=2)
    ensure(not refused.accepted and "unbound identifier" in refused.error, "sibling leaked from another unit")


def _bundled_workers() -> None:
    prefix = """Inductive n : Type := z : n | s (x : n) : n.
Definition A : Type := n.
Definition copy (x : A) (y : A) (k : A) (p : A) : A := x.
"""
    group = "".join(f"Definition d{i} : A := copy z (s z) z z.\n" for i in range(8))
    tail = "".join(f"Definition t{i} : A := d{i}.\n" for i in range(5))
    # Both full-width and uneven groups, with dependencies at the boundary.
    units = {"Main": (prefix + group + tail).encode()}
    serial = check_gallina_package("Main", units, memo_limit=1)
    for jobs in (2, 3, 4):
        parallel = check_gallina_package("Main", units, jobs=jobs, memo_limit=1)
        ensure(serial.accepted and parallel == serial and parallel.work == serial.work, "package or resource drift")
        ensure(parallel.parallel_bodies == 13 and parallel.parallel_prefixes == jobs * 2,
               "expected one checked prefix per task, bounded by worker count")
        ensure(parallel.work.reduction_resets == 8 and parallel.memo_hits == serial.memo_hits,
               "memo state crossed definitions")

    # Refuse in the middle of the first bundle and in a later bundle.
    bad = group.replace("d1 : A", "d1 : Prop").replace("d4 : A", "d4 : Type")
    program = prefix + bad + "Definition unfinished"
    for reference, shadow in ((False, True), (True, False)):
        serial = parse_and_check_gallina(program, reference=reference, shadow=shadow)
        parallel = parse_and_check_gallina(program, jobs=2, reference=reference, shadow=shadow)
        ensure(serial.status == "rejected" and "type mismatch" in serial.error and parallel == serial,
               "later worker or parser failure hid the first refusal")
        ensure(parallel.parallel_bodies == 2 and parallel.work == serial.work,
               "counted work after the first refused declaration")

    # Even a malformed task cannot use an earlier sibling as a checked definition.
    env = MiniCicEnv()
    a = DefDecl("a", TypeSort(0), PropSort())
    b = DefDecl("b", TypeSort(0), Const("a"))
    _, results = _check_bundle(0, env, (a, b, a))
    ensure(len(results) == 2 and results[0].error is None and results[1].error is not None,
           "unpublished definition escaped its check")
    ensure(not env.defs and not env.order and env.work == MiniCicWork(), "worker changed the common prefix")


def _pending_failure() -> None:
    source = "Definition a : Type := Prop. Definition b : Type := Prop."
    a = DefDecl("a", TypeSort(0), PropSort())
    b = DefDecl("b", TypeSort(0), PropSort())
    changed = DefDecl("b", TypeSort(0), Const("a"))
    for jobs in ([[a]], [[b], [a]], [[a], [a]], [[a], [changed]], [[a], [b], [a]], [[a, b], []], [[a], []]):
        def invalid(_worker: object, groups: Iterator[int], *_args: object,
                    rows: list[list[DefDecl]] = jobs, **_kwargs: object) -> list[tuple[int, list[_BodyResult]]]:
            group = next(groups)
            return [(group, [_BodyResult(decl, 0, 0, MiniCicWork()) for decl in row]) for row in rows]

        with patch.object(ProcessPoolExecutor, "map", side_effect=invalid):
            result = parse_and_check_gallina(source, jobs=2)
            ensure(result.status == "exhausted" and not result.digest_sha256, f"bad join: {result}")
    # Keep the exact body syntax, change its prefix and replay the first group's answers.
    family = "Definition A : Type := n. Definition a : A := z. Definition b : A := z."
    valid = "Inductive n : Type := z : n. " + family
    changed_prefix = valid.replace("A : Type := n", "A : Type := Prop")
    ensure(parse_and_check_gallina(changed_prefix).status == "rejected", "changed prefix did not matter")
    saved: list[tuple[int, list[_BodyResult]]] = []

    def replay(_worker: object, groups: Iterator[int], prefixes: Iterator[MiniCicEnv],
               bundles: tuple[tuple[DefDecl, ...], ...], **_kwargs: object) -> list[tuple[int, list[_BodyResult]]]:
        if not saved:
            saved.extend(_check_bundle(next(groups), next(prefixes), bundle) for bundle in bundles)
        return saved

    with patch.object(ProcessPoolExecutor, "map", side_effect=replay):
        ensure(parse_and_check_gallina(valid, jobs=2).accepted, "good prefix refused")
        result = parse_and_check_gallina(changed_prefix, jobs=2)
        ensure(result.status == "exhausted" and not result.checked_declarations, "accepted an old group's results")
    for failure in (CancelledError(), TimeoutError()):
        with patch.object(ProcessPoolExecutor, "map", side_effect=failure):
            result = parse_and_check_gallina(source, jobs=2)
            ensure(result.status == "exhausted" and not result.checked_declarations, f"lost job: {result}")
    env = MiniCicEnv()
    with ProcessPoolExecutor(2) as pool:
        parser = _GallinaKernelModuleParser(source.replace("b : Type", "b : Prop"), env, pool=pool)
        with raises(MiniCicError):
            parser.parse_module()
    ensure(not env.defs and not env.order, "worker failure published a partial group")


def _dual_kernel_package() -> None:
    units = {**_PACKAGE_UNITS, "Base": _PACKAGE_UNITS["Base"].replace(b"\n", b"\r\n")}
    with tempfile.TemporaryDirectory(prefix="holdfast-dual-package-") as tmp:
        directory = Path(tmp)
        for name, data in units.items():
            (directory / f"{name}.v").write_bytes(data)
        args = ["check-minicic", str(directory / "Consumer.v"), "--dual", "--jobs", "2",
                "--dependency", str(directory / "Shift.v"), "--dependency", str(directory / "Base.v")]
        code, payload = _run_cli(args)
        ensure(code == 0 and payload.get("rocq_verified") is True, f"dual package replay failed: {payload}")
        ensure(payload.get("checked_units") == ["Base", "Shift", "Consumer"], f"wrong replay order: {payload}")
        ensure(payload.get("source_sha256") == {name: sha256_bytes(data) for name, data in units.items()},
               f"package report did not bind exact source bytes: {payload}")
        ensure(payload.get("assumptions") == [], f"unexpected package assumptions: {payload}")

        sidecar = directory / "dual.json"
        sidecar.write_text(json.dumps(payload), encoding="utf-8")
        receipt = directory / "receipt.json"
        receipt.write_text(json.dumps({"dual_kernel_sha256": sha256_bytes(sidecar.read_bytes())}), encoding="utf-8")
        status, statement = _run_cli(["statement", "--receipt", str(receipt), "--dual-kernel", str(sidecar)])
        ensure(status == 0 and payload.get("agreed") is True and statement["dual_kernel"] == payload,
               "verification statement lost real dual replay evidence")


def _cli_extension_subcommands() -> None:

    for ok_argv in (
        ["check-modal", "--shape", "scalar", "--local"],
        ["specialize-staged", "--template", "Get", "--mode", "in"],
        ["check-quotient"],
        ["check-ifc"],
        ["check-session"],
        ["check-credits", "--budget", "4"],
        ["check-itree", "--fuel", "3"],
        ["check-layout"],
        ["saturate-slotted"],
    ):
        code, payload = _run_cli(ok_argv)
        ensure(code == 0 and payload.get("accepted") is True, f"expected CLI accept for {ok_argv}: {payload}")

    bad_code, bad_layout = _run_cli(["check-layout", "--misaligned-cap"])
    ensure(bad_code == 1 and bad_layout.get("accepted") is False, "misaligned cap CLI should return 1")

    with tempfile.TemporaryDirectory(prefix="holdfast-cli-minicic-") as tmp:
        tmp_dir = Path(tmp)
        src_path = tmp_dir / "dual.v"
        src_path.write_text(_DUAL_CHECK_GALLINA, encoding="utf-8")
        c_ok, p_ok = _run_cli(["check-minicic", str(src_path)])
        ensure(c_ok == 0 and p_ok.get("accepted") is True, f"check-minicic CLI failed: {p_ok}")
        ensure(_run_cli(["check-minicic", str(src_path), "--reference"]) == (c_ok, p_ok),
               "reference and optimized checks must agree")
        ensure(_run_cli(["check-minicic", str(src_path), "--shadow", "--jobs", "2"]) == (c_ok, p_ok),
               "shadow changed the standalone kernel verdict")

        modal_spec = tmp_dir / "modal.json"
        modal_spec.write_text(json.dumps({"name": "hdr", "shape": "immutable_flat", "loan": "in", "local": True}), encoding="utf-8")
        c_mod, p_mod = _run_cli(["check-modal", "--spec", str(modal_spec)])
        ensure(c_mod == 0 and p_mod.get("accepted") is True, f"check-modal --spec failed: {p_mod}")

        layout_spec = tmp_dir / "layout.json"
        layout_spec.write_text(
            json.dumps({
                "name": "CustomFrame",
                "total_bits": 128,
                "fields": [{"name": "a", "bit_off": 0, "bit_width": 64}, {"name": "b", "bit_off": 32, "bit_width": 64}],
            }),
            encoding="utf-8",
        )
        c_lay, p_lay = _run_cli(["check-layout", "--spec", str(layout_spec)])
        ensure(c_lay == 1 and p_lay.get("accepted") is False, f"check-layout --spec should fail overlap: {p_lay}")


def cases() -> list[Case]:
    return [
        Case("MiniCIC match patterns, return annotations and dependent fix binders", _parsed_match_and_fix_binders),
        Case("Rocq MiniCicSpec proofs under minimal CIC and rocqchk", _rocq_minicic_spec_proofs, lane="toolchain"),
        Case("dual-kernel agreement between independent minicic_checker and Rocq", _dual_kernel_rocq_and_minicic_agreement, lane="toolchain"),
        Case("independent minimal-CIC package scope and input identity", _package_scope_and_identity),
        Case("bounded conversion cache respects fuel and transparency", _conversion_scope),
        Case("fused application preserves open arguments, nested binders and exact fuel", _beta_fusion),
        Case("full reduction and conversion tables reset once then bypass misses", _memo_capacity),
        Case("MiniCIC work counts preserve verdicts and include the first refusal", _work_counts),
        Case("ordered parallel MiniCIC joins respect imports and serial refusals", _worker_equivalence),
        Case("MiniCIC shares checked prefixes while isolating adjacent definitions", _bundled_workers),
        Case("cancelled or incomplete definition groups cannot publish", _pending_failure),
        Case("exact-byte minimal-CIC package replay in two kernels", _dual_kernel_package, lane="toolchain"),
        Case("structural recursion checks binder scope and application order", _structural_guard_traversal),
        Case("independent kernel universe, positivity, guard, and profile refusals", _kernel_ast_and_soundness_refusals),
        Case("CLI dispatch for Q25en-Q25ew extension subcommands", _cli_extension_subcommands),
    ]
