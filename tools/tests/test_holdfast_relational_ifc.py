# SPDX-License-Identifier: Apache-2.0
"""Tests for Rocq RelationalIFC proofs and constant-time product-program checker."""

from __future__ import annotations

import subprocess
import tempfile
from pathlib import Path

from tests.harness import TOOLS, Case, ensure
from toolchain import proofenv, rocq_cache, solver_ledger
from toolchain.relational_ifc import IfcChecker, IfcExpr, IfcStmt, RelationalContract

INDEPENDENT_CASES = True

_IFC_PROOFS = (
    "expr_noninterference",
    "ct_noninterference_and_leakage",
    "typed_noninterference",
    "ct_leakage_equiv",
    "product_soundness",
    "secret_branch_breaks_ct",
)


def _rocq_relational_ifc_proofs() -> None:
    rocq_source = (TOOLS / "rocq" / "relational_ifc.v").read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_source)
    ensure(not solver_ledger.ledger(rocq_source), "relational_ifc.v must declare zero axioms")

    compiler = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory(prefix="holdfast-ifc-") as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(
            directory,
            [("relational_ifc.v", rocq_source.encode("utf-8"))],
            compiler=compiler,
        )
        audit_file = directory / "AuditIFC.v"
        audit_lines = ["Require Import relational_ifc."]
        audit_lines.extend(f"Print Assumptions RelationalIFC.{name}." for name in _IFC_PROOFS)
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
        solver_ledger.audit(report.stdout, len(_IFC_PROOFS), "RelationalIFC", ())
        reported_axioms = rocq_cache.check_kernel(directory, ["relational_ifc"])
        ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _product_program_rocq_replay() -> None:
    checker = IfcChecker()
    contract = RelationalContract(
        name="MaskedKey",
        var_labels={"pub": "Public", "key": "Secret", "out": "Secret"},
        require_constant_time=True,
        allowed_policies=frozenset({"AuditTag"}),
    )
    ok_body = IfcStmt(
        kind="seq",
        stmts=(
            IfcStmt(
                kind="assign",
                target="out",
                expr=IfcExpr("mask_select", args=(IfcExpr("var", "key"), IfcExpr("var", "pub"), IfcExpr("const", value=0))),
            ),
            IfcStmt(kind="load", target="pub", expr=IfcExpr("var", "pub")),
        ),
    )
    verdict = checker.check(contract, ok_body)
    ensure(verdict.accepted and verdict.constant_time, "CT masked select + public load should pass")
    solver_ledger.check_kernel_profile(verdict.product_gallina)

    compiler = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory(prefix="holdfast-ifc-prod-") as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(
            directory,
            [("ifc_product.v", verdict.product_gallina.encode("utf-8"))],
            compiler=compiler,
        )
        audit_file = directory / "AuditProduct.v"
        audit_file.write_text(
            "Require Import ifc_product.\n"
            "Print Assumptions Product_MaskedKey.product_public_output_equal.\n",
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
        solver_ledger.audit(report.stdout, 1, "Product_MaskedKey", ())
        reported_axioms = rocq_cache.check_kernel(directory, ["ifc_product"])
        ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _ifc_and_ct_refusals() -> None:
    checker = IfcChecker()
    contract = RelationalContract(
        name="CryptoCheck",
        var_labels={"pub": "Public", "sec": "Secret"},
        require_constant_time=True,
        allowed_policies=frozenset({"ReleaseDigest"}),
    )

    secret_branch = IfcStmt(
        kind="if",
        expr=IfcExpr("var", "sec"),
        then_branch=IfcStmt("assign", target="sec", expr=IfcExpr("const", value=1)),
        else_branch=IfcStmt("assign", target="sec", expr=IfcExpr("const", value=2)),
    )
    v_branch = checker.check(contract, secret_branch)
    ensure(not v_branch.accepted and v_branch.diagnostics[0].code == "ifc-ct-secret-branch", "secret branch allowed")

    secret_index = IfcStmt(kind="load", target="sec", expr=IfcExpr("var", "sec"))
    v_idx = checker.check(contract, secret_index)
    ensure(not v_idx.accepted and v_idx.diagnostics[0].code == "ifc-ct-secret-index", "secret index allowed")

    direct_leak = IfcStmt(kind="assign", target="pub", expr=IfcExpr("var", "sec"))
    v_leak = checker.check(contract, direct_leak)
    ensure(not v_leak.accepted and v_leak.diagnostics[0].code == "ifc-secret-to-public-flow", "leak allowed")

    bad_decl = IfcStmt(kind="declassify", target="pub", expr=IfcExpr("var", "sec"), policy_id="UnknownPolicy")
    v_bad_decl = checker.check(contract, bad_decl)
    ensure(
        not v_bad_decl.accepted and v_bad_decl.diagnostics[0].code == "ifc-unauthorized-declassify",
        "unauthorized declassify allowed",
    )

    ok_decl = IfcStmt(kind="declassify", target="pub", expr=IfcExpr("var", "sec"), policy_id="ReleaseDigest")
    v_ok_decl = checker.check(contract, ok_decl)
    ensure(v_ok_decl.accepted and v_ok_decl.declassifications == ("pub:ReleaseDigest",), "authorized decl failed")


def cases() -> list[Case]:
    return [
        Case("Rocq RelationalIFC proofs under minimal CIC and rocqchk", _rocq_relational_ifc_proofs, lane="toolchain"),
        Case("product-program Gallina replay in Rocq and rocqchk", _product_program_rocq_replay, lane="toolchain"),
        Case("CT secret branch/index, direct leak, and declassify policy checks", _ifc_and_ct_refusals),
    ]
