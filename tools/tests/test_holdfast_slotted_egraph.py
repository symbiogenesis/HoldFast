# SPDX-License-Identifier: Apache-2.0
"""Tests for Rocq SlottedEGraphSoundness and binder-aware SlottedEGraph."""

from __future__ import annotations

import subprocess
import tempfile
import time
from pathlib import Path

from tests.harness import TOOLS, Case, ensure
from toolchain import elaborate as hf_elaborate
from toolchain import parser as hf_parser
from toolchain import proofenv, rocq_cache, solver_ledger
from toolchain.ast import HoldFastError
from toolchain.proof_certificates import VersionedEGraph
from toolchain.slotted_egraph import (
    MAX_SLOTTED_NODES,
    SlottedEGraph,
    SlottedExpr,
    SlottedRewriteRule,
)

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
    reported_axioms, _, _ = rocq_cache.verify_gallina_units(
        [("slotted_egraph_soundness.v", rocq_source.encode("utf-8"))],
        audit_imports=("slotted_egraph_soundness",),
        theorem_refs=[f"SlottedEGraphSoundness.{name}" for name in _SLOTTED_PROOFS],
        module_name="SlottedEGraphSoundness",
        audit_filename="AuditSlotted.v",
        prefix="holdfast-slotted-",
    )
    ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _slotted_saturation_and_rocq_replay() -> None:
    eg = SlottedEGraph()

    # 1. Alpha-equivalent lambdas map to identical canonical e-class automatically
    lam_x = SlottedExpr("lam", binder="x", children=(SlottedExpr("app", children=(SlottedExpr("const", name="f"), SlottedExpr("var", name="x"))),))
    lam_y = SlottedExpr("lam", binder="y", children=(SlottedExpr("app", children=(SlottedExpr("const", name="f"), SlottedExpr("var", name="y"))),))
    res_alpha = eg.saturate_and_explain(lam_x, lam_y)
    ensure(res_alpha.equivalent and res_alpha.proof_steps == ("alpha_refl",), "alpha-equivalent lambdas should share e-class")

    # Keep bound x, free_y and a free name "$slot_0" distinct.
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
                ("slotted_nested.v", _nested_certificate().encode("utf-8")),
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
            directory, ["slotted_egraph_soundness", "slotted_cert1", "slotted_cert2", "slotted_nested"]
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


def _nested_certificate() -> str:
    def lam(name: str, body: SlottedExpr) -> SlottedExpr:
        return SlottedExpr("lam", binder=name, children=(body,))

    def app(f: SlottedExpr, a: SlottedExpr) -> SlottedExpr:
        return SlottedExpr("app", children=(f, a))

    x, y, h, a, w = (SlottedExpr("var", name=n) for n in "xyhaw")
    lhs = lam("x", app(app(lam("y", lam("z", app(app(h, x), y))), w), a))
    rhs = lam("x", app(app(h, x), w))
    graph = SlottedEGraph()
    ensure(not graph.saturate_and_explain(lhs, lam("x", app(app(h, a), w))).equivalent, "captured outer x")
    first = graph.saturate_and_explain(lhs, rhs)
    ensure(first.equivalent and "CBeta" in first.emitted_gallina, "missing nested beta proof")
    ensure("CRule" not in first.emitted_gallina, "congruence assumed an equation")
    ensure(graph.saturate_and_explain(lhs, rhs) == first, "repeated query lost its endpoints")
    return first.emitted_gallina


def _nested_beta_and_endpoints() -> None:
    _nested_certificate()
    x, y = (SlottedExpr("var", name=n) for n in "xy")
    graph = SlottedEGraph()
    graph.push_version()
    for i in range(MAX_SLOTTED_NODES):
        graph.add(SlottedExpr("const", name=str(i)))
    exhausted = graph.saturate_and_explain(x, y)
    ensure(exhausted.budget_exhausted and not exhausted.equivalent, "overflow aliased fresh nodes")
    graph.pop_version()
    ensure(graph.saturate_and_explain(x, x).equivalent, "budget not restored on rollback")
    graph = SlottedEGraph()
    rule = SlottedRewriteRule("known", x, y, "fact")
    ensure(graph.saturate_and_explain(x, y, (rule,)).equivalent, "explicit assumption lost")
    ensure(not graph.saturate_and_explain(x, y).equivalent, "out-of-scope assumption reused")


def _slotted_scaling_and_perf() -> None:
    rule = SlottedRewriteRule(
        name="plus_zero",
        lhs=SlottedExpr("app", children=(SlottedExpr("const", name="add0"), SlottedExpr("pvar", name="P"))),
        rhs=SlottedExpr("pvar", name="P"),
        rocq_lemma="Nat.add_0_r",
    )
    inner = SlottedExpr(
        "app",
        children=(
            SlottedExpr("lam", binder="w", children=(SlottedExpr("var", name="w"),)),
            SlottedExpr("var", name="z"),
        ),
    )
    for _ in range(80):
        inner = SlottedExpr("app", children=(SlottedExpr("const", name="add0"), inner))
    lhs = SlottedExpr("lam", binder="z", children=(inner,))
    rhs = SlottedExpr("lam", binder="q", children=(SlottedExpr("var", name="q"),))
    eg = SlottedEGraph()
    t0 = time.perf_counter()
    res = eg.saturate_and_explain(lhs, rhs, rules=(rule,))
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    ensure(res.equivalent and not res.budget_exhausted, "depth=80 slotted saturation failed")
    ensure(elapsed_ms < 50.0, f"depth=80 slotted saturation regressed to {elapsed_ms:.2f}ms")


def _default_elaborator_slotted_wiring() -> None:
    root = TOOLS.parent
    src = (
        # REUSE-IgnoreStart
        b"// SPDX-License-Identifier: Apache-2.0\n"
        # REUSE-IgnoreEnd
        b"module SlottedWiring;\n"
        b"public lemma AlphaBetaCongr(Fn(Nat) -> Nat f, Nat a, Nat b)\n"
        b"    requires a == b\n"
        b"    ensures ((Nat x) => ((Nat w) => f(w))(x))(a) == ((Nat y) => f(y))(b)\n"
        b"    proof\n"
        b"    {\n"
        b"        assert ((Nat x) => ((Nat w) => f(w))(x))(a) == ((Nat y) => f(y))(b);\n"
        b"    }\n"
        b"public lemma AlphaLamEq(Fn(Nat) -> Nat f)\n"
        b"    ensures ((Nat x) => ((Nat w) => f(w))(x)) == ((Nat y) => f(y))\n"
        b"    proof\n"
        b"    {\n"
        b"        assert ((Nat x) => ((Nat w) => f(w))(x)) == ((Nat y) => f(y));\n"
        b"    }\n"
    )
    bad_capture = (
        # REUSE-IgnoreStart
        b"// SPDX-License-Identifier: Apache-2.0\n"
        # REUSE-IgnoreEnd
        b"module SlottedBadCapture;\n"
        b"public lemma BadCapture(Nat y)\n"
        b"    ensures ((Nat x) => x) == ((Nat x) => y)\n"
        b"    proof\n"
        b"    {\n"
        b"        assert ((Nat x) => x) == ((Nat x) => y);\n"
        b"    }\n"
    )
    with hf_parser.cached_build(root) as compiled:
        parsed_ok = hf_parser.parse_source(compiled, src, surface=True)
        parsed_bad = hf_parser.parse_source(compiled, bad_capture, surface=True)

    elab_ok = hf_elaborate.elaborate(src, parsed_ok)
    thms = [
        line.split()[1]
        for line in elab_ok.gallina.splitlines()
        if line.startswith("Definition holdfast_d")
    ]
    ensure(len(thms) >= 2, f"expected elaborated theorems in SlottedWiring, got {thms}")

    # Directly verify _prove_with_slotted_egraph emits an axiom-free proof term when invoked on binder/beta equalities.
    proto = hf_elaborate._SurfaceSyntaxDecoder(src)
    probe = hf_elaborate._Elaborator(proto)
    fn_ty = probe.pi(probe.globals["Nat"].term, probe.globals["Nat"].term)
    f_var = probe.fresh(fn_ty)
    x_var = probe.fresh(probe.globals["Nat"].term)
    w_var = probe.fresh(probe.globals["Nat"].term)
    y_var = probe.fresh(probe.globals["Nat"].term)
    inner_lam = hf_elaborate._term(
        "lam", probe.globals["Nat"].term, hf_elaborate._app(f_var, w_var), value=w_var.value,
    )
    outer_lhs = hf_elaborate._term(
        "lam", probe.globals["Nat"].term, hf_elaborate._app(inner_lam, x_var), value=x_var.value,
    )
    outer_rhs = hf_elaborate._term(
        "lam", probe.globals["Nat"].term, hf_elaborate._app(f_var, y_var), value=y_var.value,
    )
    eg_probe = VersionedEGraph(probe)
    slotted_p = probe._prove_with_slotted_egraph(fn_ty, outer_lhs, outer_rhs, eg_probe, (), allow_refl=True)
    ensure(slotted_p is not None, "expected _prove_with_slotted_egraph to discharge alpha/beta lambda equality")

    bad_rejected = False
    try:
        hf_elaborate.elaborate(bad_capture, parsed_bad)
    except HoldFastError:
        bad_rejected = True
    ensure(bad_rejected, "capture-avoidance negative ((Nat x) => x) == ((Nat x) => y) was accepted")

    compiler = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory(prefix="holdfast-slotted-wiring-") as temporary:
        directory = Path(temporary)
        v_text, _ = rocq_cache.use_cached_prelude(
            elab_ok.gallina
            + "\nImport HoldFast_SlottedWiring.\n"
            + "".join(f"Print Assumptions {thm}.\n" for thm in thms),
            directory,
        )
        v_file = directory / "slotted_wiring.v"
        v_file.write_text(v_text, encoding="utf-8")
        report = subprocess.run(
            [*compiler, v_file.name],
            cwd=directory,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=True,
            timeout=60,
        )
        solver_ledger.audit(report.stdout, len(thms), "SlottedWiring", ())
        axioms = rocq_cache.check_kernel(directory, ["slotted_wiring"])
        ensure(not axioms, f"rocqchk reported unexpected axioms on SlottedWiring: {axioms}")


def cases() -> list[Case]:
    return [
        Case("Rocq SlottedEGraphSoundness proofs under minimal CIC and rocqchk", _rocq_slotted_egraph_proofs, lane="toolchain"),
        Case("slotted alpha/beta/binder saturation and emitted Rocq replay", _slotted_saturation_and_rocq_replay, lane="toolchain"),
        Case("trail-backed push_version/pop_version rollback", _version_rollback_and_budget),
        Case("nested beta scopes, proof endpoints and graph budgets", _nested_beta_and_endpoints),
        Case("slotted e-graph O(N) scaling at depth=80", _slotted_scaling_and_perf),
        Case("default elaborator slotted alpha/beta wiring and Rocq audit", _default_elaborator_slotted_wiring, lane="toolchain"),
    ]
