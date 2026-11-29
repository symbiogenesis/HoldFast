# SPDX-License-Identifier: Apache-2.0
"""Tests for Rocq SlottedEGraphSoundness and binder-aware SlottedEGraph."""

from __future__ import annotations

import subprocess
import tempfile
from pathlib import Path

from tests.harness import TOOLS, Case, ensure
from toolchain import proofenv, rocq_cache, solver_ledger
from toolchain.slotted_egraph import SlottedEGraph, SlottedExpr, SlottedRewriteRule

INDEPENDENT_CASES = True

_SLOTTED_PROOFS = (
    "shift_zero_id",
    "shift_free_lam_preserves_const",
    "check_cert_sound",
    "eval_subst_sound",
    "beta_eval_sound",
    "slotted_cert_sound",
    "higher_order_congr_beta",
)


def _rocq_slotted_egraph_proofs() -> None:
    rocq_source = (TOOLS / "rocq" / "slotted_egraph_soundness.v").read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_source)
    ensure(not solver_ledger.ledger(rocq_source), "slotted_egraph_soundness.v must declare zero axioms")

    compiler = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory(prefix="holdfast-slotted-") as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(
            directory,
            [("slotted_egraph_soundness.v", rocq_source.encode("utf-8"))],
            compiler=compiler,
        )
        audit_file = directory / "AuditSlotted.v"
        audit_lines = ["Require Import slotted_egraph_soundness."]
        audit_lines.extend(
            f"Print Assumptions SlottedEGraphSoundness.{name}." for name in _SLOTTED_PROOFS
        )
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
        solver_ledger.audit(report.stdout, len(_SLOTTED_PROOFS), "SlottedEGraphSoundness", ())
        reported_axioms = rocq_cache.check_kernel(directory, ["slotted_egraph_soundness"])
        ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _slotted_saturation_and_rocq_replay() -> None:
    eg = SlottedEGraph()

    # 1. Alpha-equivalent lambdas map to identical canonical e-class automatically
    lam_x = SlottedExpr("lam", binder="x", children=(SlottedExpr("app", children=(SlottedExpr("const", name="f"), SlottedExpr("var", name="x"))),))
    lam_y = SlottedExpr("lam", binder="y", children=(SlottedExpr("app", children=(SlottedExpr("const", name="f"), SlottedExpr("var", name="y"))),))
    res_alpha = eg.saturate_and_explain(lam_x, lam_y)
    ensure(res_alpha.equivalent and res_alpha.proof_steps == ("alpha_refl",), "alpha-equivalent lambdas should share e-class")

    # 2. Capture-avoidance check: (lam x. x) vs (lam x. free_y) and free var named "$slot_0" must NEVER collide
    id_lam = SlottedExpr("lam", binder="x", children=(SlottedExpr("var", name="x"),))
    const_lam = SlottedExpr("lam", binder="x", children=(SlottedExpr("var", name="free_y"),))
    res_cap = eg.saturate_and_explain(id_lam, const_lam)
    ensure(not res_cap.equivalent, "bound slot must never capture or equate free variable")

    slot_collision_lam = SlottedExpr("lam", binder="x", children=(SlottedExpr("var", name="$slot_0"),))
    res_slot_coll = eg.saturate_and_explain(id_lam, slot_collision_lam)
    ensure(not res_slot_coll.equivalent, "free variable literally named '$slot_0' must NEVER collide with bound slot 0")

    # 3. Congruence + beta-reduction under binder + pattern-variable rule rewrite
    rule = SlottedRewriteRule(
        name="plus_zero",
        lhs=SlottedExpr("app", children=(SlottedExpr("const", name="add0"), SlottedExpr("pvar", name="P"))),
        rhs=SlottedExpr("pvar", name="P"),
        rocq_lemma="Nat.add_0_r",
    )
    lhs = SlottedExpr(
        "lam",
        binder="z",
        children=(
            SlottedExpr(
                "app",
                children=(
                    SlottedExpr("const", name="add0"),
                    SlottedExpr(
                        "app",
                        children=(
                            SlottedExpr("lam", binder="w", children=(SlottedExpr("var", name="w"),)),
                            SlottedExpr("var", name="z"),
                        ),
                    ),
                ),
            ),
        ),
    )
    rhs = SlottedExpr("lam", binder="q", children=(SlottedExpr("var", name="q"),))
    res_sat1 = eg.saturate_and_explain(lhs, rhs, rules=(rule,))
    ensure(res_sat1.equivalent and len(res_sat1.proof_steps) >= 1, "beta + rule under lambda should saturate cleanly")

    # Second distinct pair: top-level beta reduction without rule
    eg2 = SlottedEGraph()
    lhs2 = SlottedExpr(
        "app",
        children=(
            SlottedExpr("lam", binder="a", children=(SlottedExpr("app", children=(SlottedExpr("const", name="g"), SlottedExpr("var", name="a"))),)),
            SlottedExpr("const", name="k"),
        ),
    )
    rhs2 = SlottedExpr("app", children=(SlottedExpr("const", name="g"), SlottedExpr("const", name="k")))
    res_sat2 = eg2.saturate_and_explain(lhs2, rhs2)
    ensure(res_sat2.equivalent and res_sat2.emitted_gallina != res_sat1.emitted_gallina, "distinct pairs must emit distinct SlottedCert modules")

    # Replay BOTH emitted SlottedCert Gallina certificates against slotted_egraph_soundness.v in Rocq
    base_rocq = (TOOLS / "rocq" / "slotted_egraph_soundness.v").read_bytes()
    solver_ledger.check_kernel_profile(res_sat1.emitted_gallina)
    solver_ledger.check_kernel_profile(res_sat2.emitted_gallina)
    compiler = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory(prefix="holdfast-slotted-emit-") as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(
            directory,
            [
                ("slotted_egraph_soundness.v", base_rocq),
                ("slotted_cert1.v", res_sat1.emitted_gallina.encode("utf-8")),
                ("slotted_cert2.v", res_sat2.emitted_gallina.encode("utf-8")),
            ],
            compiler=compiler,
        )
        for mod_file, audit_name in (("slotted_cert1", "Audit1.v"), ("slotted_cert2", "Audit2.v")):
            audit_file = directory / audit_name
            audit_file.write_text(
                f"Require Import {mod_file}.\n"
                "Print Assumptions SlottedCertificate.emitted_slotted_cert_sound.\n",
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
            solver_ledger.audit(report.stdout, 1, "SlottedCertificate", ())
        reported_axioms = rocq_cache.check_kernel(
            directory, ["slotted_egraph_soundness", "slotted_cert1", "slotted_cert2"]
        )
        ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _version_rollback_and_budget() -> None:
    eg = SlottedEGraph()
    a = SlottedExpr("const", name="a")
    b = SlottedExpr("const", name="b")
    c = SlottedExpr("const", name="c")
    ia = eg.add(a)
    ib = eg.add(b)
    ic = eg.add(c)
    eg.push_version()
    eg.union(ia, ib, "branch_eq")
    ensure(eg.equivalent(a, b), "union inside push_version must hold")
    eg.pop_version()
    ensure(not eg.equivalent(a, b), "pop_version must roll back branch union")
    ensure(eg.find(ic) == ic, "unrelated class must remain intact")


def cases() -> list[Case]:
    return [
        Case("Rocq SlottedEGraphSoundness proofs under minimal CIC and rocqchk", _rocq_slotted_egraph_proofs, lane="toolchain"),
        Case("slotted alpha/beta/binder saturation and emitted Rocq replay", _slotted_saturation_and_rocq_replay, lane="toolchain"),
        Case("trail-backed push_version/pop_version rollback", _version_rollback_and_budget),
    ]
