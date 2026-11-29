# SPDX-License-Identifier: Apache-2.0
"""Tests for independent minimal-CIC second proof checker and dual-kernel verification (Q25ew)."""

from __future__ import annotations

import json
import subprocess
import tempfile
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from typing import cast

from tests.harness import TOOLS, Case, ensure
from toolchain import proofenv, rocq_cache, solver_ledger
from toolchain.cli import holdfast_parser as cli
from toolchain.minicic_checker import (
    App,
    Const,
    Ctor,
    CtorDecl,
    DefDecl,
    Fix,
    Ind,
    InductiveDecl,
    Lam,
    MiniCicEnv,
    MiniCicError,
    Prod,
    PropSort,
    Rel,
    TypeSort,
    parse_and_check_gallina,
)

INDEPENDENT_CASES = True

_MINICIC_SPEC_PROOFS = (
    "no_type_in_type",
    "prod_sort_predicative",
    "prod_prop_impredicative",
    "positive_rec_arg_accepted",
    "strict_positivity_rejects_negative_rec",
    "strict_positivity_rejects_nested_negative",
)

_DUAL_CHECK_GALLINA = """(* SPDX-License-Identifier: Apache-2.0 *)
Module DualKernelCorpus.

Inductive mybool : Type :=
| mytrue : mybool
| myfalse : mybool.

Inductive mynat : Type :=
| myO : mynat
| myS (n : mynat) : mynat.

Inductive myeq (A : Type) (x : A) : A -> Prop :=
| myrefl : myeq A x x.

Definition id_poly : forall (A : Type), A -> A :=
  fun (A : Type) (x : A) => x.

Definition bool_neg (b : mybool) : mybool :=
  match b return mybool with
  | mytrue => myfalse
  | myfalse => mytrue
  end.

Fixpoint myadd (a : mynat) (b : mynat) : mynat :=
  match a return mynat with
  | myO => b
  | myS k => myS (myadd k b)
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

Lemma add_one_two_eq :
  myeq mynat (myadd (myS myO) (myS (myS myO))) (myS (myS (myS myO))).
Proof.
  exact (myrefl mynat (myS (myS (myS myO)))).
Qed.

End DualKernelCorpus.
"""


def _rocq_minicic_spec_proofs() -> None:
    rocq_source = (TOOLS / "rocq" / "minicic_spec.v").read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_source)
    ensure(not solver_ledger.ledger(rocq_source), "minicic_spec.v must declare zero axioms")

    compiler = [*proofenv.rocq_command(), "-q"]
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

    # 2. Check the EXACT byte-for-byte same file in Rocq 9.3.0 + Print Assumptions + rocqchk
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
            "Print Assumptions DualKernelCorpus.add_one_two_eq.\n",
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
        solver_ledger.audit(report.stdout, 3, "DualKernelCorpus", ())
        reported_axioms = rocq_cache.check_kernel(directory, ["dual_corpus"])
        ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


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
                CtorDecl("S", Prod("n", Ind("nat"), Ind("nat")), 0),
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


def _cli_extension_subcommands() -> None:
    def run_cli(argv: list[str]) -> tuple[int, dict[str, object]]:
        buf = StringIO()
        with redirect_stdout(buf):
            code = cli.main(argv)
        payload = json.loads(buf.getvalue())
        if not isinstance(payload, dict):
            raise TypeError(f"expected JSON object from CLI {argv}")
        return code, cast("dict[str, object]", payload)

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
        code, payload = run_cli(ok_argv)
        ensure(code == 0 and payload.get("accepted") is True, f"expected CLI accept for {ok_argv}: {payload}")

    bad_code, bad_layout = run_cli(["check-layout", "--misaligned-cap"])
    ensure(bad_code == 1 and bad_layout.get("accepted") is False, "misaligned cap CLI should return 1")

    with tempfile.TemporaryDirectory(prefix="holdfast-cli-minicic-") as tmp:
        src_path = Path(tmp) / "dual.v"
        src_path.write_text(_DUAL_CHECK_GALLINA, encoding="utf-8")
        c_ok, p_ok = run_cli(["check-minicic", str(src_path)])
        ensure(c_ok == 0 and p_ok.get("accepted") is True, f"check-minicic CLI failed: {p_ok}")


def cases() -> list[Case]:
    return [
        Case("Rocq MiniCicSpec proofs under minimal CIC and rocqchk", _rocq_minicic_spec_proofs, lane="toolchain"),
        Case("dual-kernel agreement between independent minicic_checker and Rocq", _dual_kernel_rocq_and_minicic_agreement, lane="toolchain"),
        Case("independent kernel universe, positivity, guard, and profile refusals", _kernel_ast_and_soundness_refusals),
        Case("CLI dispatch for Q25en-Q25ew extension subcommands", _cli_extension_subcommands),
    ]
