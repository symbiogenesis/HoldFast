# SPDX-License-Identifier: Apache-2.0
"""Tests for Rocq RelationalIFC proofs and constant-time product-program checker."""

from __future__ import annotations

import json
import tempfile
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path

from tests.harness import TOOLS, Case, ensure
from toolchain import rocq_cache, solver_ledger
from toolchain.cli import holdfast_parser
from toolchain.relational_ifc import (
    IfcChecker,
    IfcExpr,
    IfcStmt,
    RelationalContract,
    stateful_example,
    verify_ct_c11_oracle,
)

INDEPENDENT_CASES = True

_IFC_PROOFS = (
    "sec_to_graded_le",
    "sec_to_graded_join",
    "expr_noninterference",
    "ct_noninterference_and_leakage",
    "typed_noninterference",
    "ct_leakage_equiv",
    "product_soundness",
    "declassify_delimited_noninterference",
    "secret_branch_breaks_ct",
    "secret_load_breaks_ct",
    "secret_repeat_breaks_ct",
    "declassify_program_noninterference",
    "stateful_ct_noninterference_and_leakage",
    "secret_store_addr_breaks_ct",
    "secret_to_public_mem_breaks_ni",
)

_LOWERING_PROOFS = (
    "secret_write_preserves_public",
    "emit_exact",
    "produces_exact",
    "lower_typed",
    "lower_refines",
    "typed_secure",
    "single_run_certificate",
    "all_outcomes_product",
    "structured_realizes",
    "distinct_regions",
    "same_region_offset",
    "loop_trace",
    "secret_loop_refused",
    "secret_address_refused",
    "crossed_bank_refused",
    "missing_loop_exit_refused",
    "possible_fault_refused",
    "absent_outcomes_refused",
)


def _ifc_rocq_deps() -> list[tuple[str, bytes]]:
    return [
        ("graded_pure.v", (TOOLS / "rocq" / "graded_pure.v").read_bytes()),
        ("graded_domains.v", (TOOLS / "rocq" / "graded_domains.v").read_bytes()),
        ("relational_ifc.v", (TOOLS / "rocq" / "relational_ifc.v").read_bytes()),
        ("relational_ifc_lowering.v", (TOOLS / "rocq" / "relational_ifc_lowering.v").read_bytes()),
    ]


def _rocq_relational_ifc_proofs() -> None:
    units = _ifc_rocq_deps()
    for name, source in units:
        ensure(not solver_ledger.ledger(source.decode("utf-8")), f"{name} must declare zero axioms")
    reported_axioms, _, _ = rocq_cache.verify_gallina_units(
        units,
        audit_imports=("relational_ifc", "relational_ifc_lowering"),
        theorem_refs=(
            *(f"RelationalIFC.{name}" for name in _IFC_PROOFS),
            *(f"IfcLowering.{name}" for name in _LOWERING_PROOFS),
        ),
        module_name="RelationalIFC",
        audit_filename="AuditIFC.v",
        prefix="holdfast-ifc-",
    )
    ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _product_program_rocq_replay() -> None:
    checker = IfcChecker()
    contract1 = RelationalContract(
        name="MaskedKey",
        var_labels={"pub": "Public", "key": "Secret", "out": "Secret"},
        require_constant_time=True,
        allowed_policies=frozenset({"AuditTag"}),
    )
    ok_body1 = IfcStmt(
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
    verdict1 = checker.check(contract1, ok_body1)
    ensure(verdict1.accepted and verdict1.constant_time, "CT masked select + public load should pass")

    contract2 = RelationalContract(
        name="PublicBranch",
        var_labels={"flag": "Public", "out": "Public", "sec": "Secret"},
        require_constant_time=True,
    )
    ok_body2 = IfcStmt(
        kind="if",
        expr=IfcExpr("var", "flag"),
        then_branch=IfcStmt("assign", target="out", expr=IfcExpr("add", args=(IfcExpr("var", "flag"), IfcExpr("const", value=1)))),
        else_branch=IfcStmt("assign", target="sec", expr=IfcExpr("var", "sec")),
    )
    verdict2 = checker.check(contract2, ok_body2)
    ensure(verdict2.accepted and verdict1.product_gallina != verdict2.product_gallina, "distinct programs must compile distinctly")

    contract3 = RelationalContract(
        name="BoundedRepeat",
        var_labels={"count": "Public", "pub": "Public", "sec": "Secret"},
        require_constant_time=True,
    )
    ok_body3 = IfcStmt(
        kind="repeat",
        expr=IfcExpr("var", "count"),
        body=IfcStmt(
            kind="seq",
            stmts=(
                IfcStmt(
                    kind="assign",
                    target="sec",
                    expr=IfcExpr(
                        "mask_select",
                        args=(IfcExpr("var", "sec"), IfcExpr("var", "pub"), IfcExpr("const", value=1)),
                    ),
                ),
                IfcStmt(kind="load", target="pub", expr=IfcExpr("var", "pub")),
            ),
        ),
    )
    verdict3 = checker.check(contract3, ok_body3)
    ensure(verdict3.accepted and verdict3.constant_time, "CT bounded repeat should pass")
    solver_ledger.check_kernel_profile(verdict1.product_gallina)
    solver_ledger.check_kernel_profile(verdict2.product_gallina)
    solver_ledger.check_kernel_profile(verdict3.product_gallina)
    release = checker.check(contract1, IfcStmt(
        "repeat", expr=IfcExpr("var", "pub"),
        body=IfcStmt("declassify", target="pub", expr=IfcExpr("var", "key"), policy_id="AuditTag"),
    ))
    ensure(release.accepted and not release.lowering_gallina, "claimed unconditional CT after release")
    stateful = checker.check(_stateful_contract(), stateful_example())
    ensure(stateful.accepted and not stateful.product_gallina, "stores used stateless typing")
    for verdict in (stateful, verdict1, verdict2, verdict3):
        ensure(bool(verdict.lowering_gallina), "missing structured lowering")
        solver_ledger.check_kernel_profile(verdict.lowering_gallina)

    # Replay an independently calculated source observation. At count one,
    # offset one in regions 1 and 2 maps to 4 and 5. Only the first bank
    # receives the masked value and the public index increments once.
    history = r"""From Stdlib Require Import Lists.List.
Require Import relational_ifc relational_ifc_lowering ifc_state.
Import ListNotations RelationalIFC IfcLowering Lowering_TwoBanks.
Definition start : Frame := fun b x => match b with Public => 1 | Secret => 0 end.
Definition out := run code start zeros.
Example observed :
  project (snd out) =
    [MEvStoreAddr 4; MEvLoadAddr 4; MEvBranch true; MEvStoreAddr 5] /\
  fst (fst out) Public 0 = 2 /\ fst (fst out) Secret 1 = 0 /\
  snd (fst out) 5 = 1 /\ snd (fst out) 4 = 0.
Proof. repeat split; reflexivity. Qed.
"""

    reported_axioms, _, _ = rocq_cache.verify_gallina_units(
        [
            *_ifc_rocq_deps(),
            ("ifc_product1.v", verdict1.product_gallina.encode("utf-8")),
            ("ifc_product2.v", verdict2.product_gallina.encode("utf-8")),
            ("ifc_product3.v", verdict3.product_gallina.encode("utf-8")),
            ("ifc_release.v", release.product_gallina.encode("utf-8")),
            ("ifc_lower1.v", verdict1.lowering_gallina.encode("utf-8")),
            ("ifc_lower2.v", verdict2.lowering_gallina.encode("utf-8")),
            ("ifc_lower3.v", verdict3.lowering_gallina.encode("utf-8")),
            ("ifc_state.v", stateful.lowering_gallina.encode("utf-8")),
            ("ifc_observed.v", history.encode("utf-8")),
        ],
        audit_imports=(
            "ifc_product1", "ifc_product2", "ifc_product3", "ifc_release",
            "ifc_lower1", "ifc_lower2", "ifc_lower3", "ifc_state", "ifc_observed",
        ),
        theorem_refs=(
            "ifc_product1.Product_MaskedKey.product_public_output_and_ct_equal",
            "Product_PublicBranch.product_public_output_and_ct_equal",
            "Product_BoundedRepeat.product_public_output_and_ct_equal",
            "ifc_release.Product_MaskedKey.released_program",
            "observed",
            *(f"Lowering_{name}.{theorem}"
              for name in ("MaskedKey", "PublicBranch", "BoundedRepeat", "TwoBanks")
              for theorem in ("target_typed", "one_run", "product")),
        ),
        module_name="Product_Compiled",
        audit_filename="AuditProduct.v",
        prefix="holdfast-ifc-prod-",
    )
    ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _stateful_contract() -> RelationalContract:
    return RelationalContract(
        name="TwoBanks",
        var_labels={"pub": "Public", "sec": "Secret"},
        mem_labels={"private": "Secret", "visible": "Public"},
    )


def _lowering_refusals() -> None:
    checker = IfcChecker()
    user = IfcExpr("var", "pub")
    secret = IfcExpr("var", "sec")
    for stmt, code in (
        (IfcStmt("load", target="pub", expr=user, region="private"), "ifc-secret-load"),
        (IfcStmt("load", target="sec", expr=user, region="missing"), "ifc-unknown-mem"),
        (IfcStmt("load", target="sec", expr=secret, region="private"), "ifc-ct-secret-index"),
        (IfcStmt("assign", target="sec", expr=IfcExpr("mask_select", args=(secret, user))), "ifc-invalid-expression"),
        (IfcStmt("assign", target="pub", expr=IfcExpr("const", value=-1)), "ifc-invalid-constant"),
        (IfcStmt("declassify", target="pub"), "ifc-invalid-statement"),
    ):
        result = checker.check(_stateful_contract(), stmt)
        ensure(not result.accepted and result.diagnostics[0].code == code, f"missed {code}")
        ensure(not result.product_gallina and not result.lowering_gallina, "published refused code")
    flow_only = RelationalContract(
        "NoCT", {"sec": "Secret", "pub": "Public"}, False, mem_labels={"visible": "Public"},
    )
    for stmt in (
        IfcStmt("store", target="visible", index=secret, expr=user),
        IfcStmt("load", target="pub", region="visible", expr=secret),
    ):
        ensure(not checker.check(flow_only, stmt).accepted, "public state revealed a secret index")
    malformed = RelationalContract("not a module name", {})
    ensure(not checker.check(malformed, IfcStmt("skip")).accepted, "malformed module accepted")
    with tempfile.TemporaryDirectory(prefix="ifc-cli-") as temp:
        spec = Path(temp) / "bad.json"
        spec.write_text(json.dumps({"var_labels": {"sec": "Secrett", "pub": "Public"}}), encoding="utf-8")
        with redirect_stderr(StringIO()) as err:
            status = holdfast_parser.main(["check-ifc", "--spec", str(spec)])
        ensure(status != 0 and "Public or Secret" in err.getvalue(), "CLI coerced a malformed label")
    with redirect_stdout(StringIO()) as out:
        status = holdfast_parser.main(["check-ifc", "--secret-branch", "--replay-rocq"])
    report = json.loads(out.getvalue())
    ensure(status == 1 and not report["accepted"] and not report["rocq_replayed"], "replayed refused branch")


def _ifc_and_ct_refusals() -> None:
    checker = IfcChecker()
    contract = RelationalContract(
        name="CryptoCheck",
        var_labels={"pub": "Public", "sec": "Secret"},
        require_constant_time=True,
        allowed_policies=frozenset({"ReleaseDigest"}),
        mem_labels={"pub_mem": "Public", "sec_mem": "Secret"},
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

    secret_repeat = IfcStmt(
        kind="repeat",
        expr=IfcExpr("var", "sec"),
        body=IfcStmt("assign", target="sec", expr=IfcExpr("const", value=1)),
    )
    v_rep = checker.check(contract, secret_repeat)
    ensure(not v_rep.accepted and v_rep.diagnostics[0].code == "ifc-ct-secret-repeat", "secret repeat allowed")

    secret_store_addr = IfcStmt(
        kind="store",
        target="sec_mem",
        index=IfcExpr("var", "sec"),
        expr=IfcExpr("const", value=1),
    )
    v_saddr = checker.check(contract, secret_store_addr)
    ensure(
        not v_saddr.accepted and v_saddr.diagnostics[0].code == "ifc-ct-secret-store-addr",
        "secret store addr allowed",
    )

    unknown_mem = IfcStmt(
        kind="store",
        target="missing_mem",
        index=IfcExpr("var", "pub"),
        expr=IfcExpr("var", "pub"),
    )
    v_umem = checker.check(contract, unknown_mem)
    ensure(not v_umem.accepted and v_umem.diagnostics[0].code == "ifc-unknown-mem", "unknown mem allowed")

    secret_to_pub_mem = IfcStmt(
        kind="store",
        target="pub_mem",
        index=IfcExpr("var", "pub"),
        expr=IfcExpr("var", "sec"),
    )
    v_spmem = checker.check(contract, secret_to_pub_mem)
    ensure(
        not v_spmem.accepted and v_spmem.diagnostics[0].code == "ifc-secret-to-public-mem",
        "secret store to public mem allowed",
    )

    non_ct_contract = RelationalContract(
        name="NonCTCheck",
        var_labels={"pub": "Public", "sec": "Secret"},
        require_constant_time=False,
        mem_labels={"pub_mem": "Public", "sec_mem": "Secret"},
    )
    for stmt in (secret_branch, secret_repeat, secret_index):
        non_ct = checker.check(non_ct_contract, stmt)
        ensure(non_ct.accepted and not non_ct.constant_time, "non-CT secret computation rejected")
        ensure(not non_ct.product_gallina, "emitted an unjustified constant-time certificate")
    implicit_pub_mem = IfcStmt(
        kind="if",
        expr=IfcExpr("var", "sec"),
        then_branch=IfcStmt("store", target="pub_mem", index=IfcExpr("var", "pub"), expr=IfcExpr("const", value=1)),
        else_branch=IfcStmt("skip"),
    )
    v_imp_mem = checker.check(non_ct_contract, implicit_pub_mem)
    ensure(
        not v_imp_mem.accepted and v_imp_mem.diagnostics[0].code == "ifc-secret-to-public-mem",
        "implicit secret pc store to public mem allowed",
    )

    ok_sec_store = IfcStmt(
        kind="store",
        target="sec_mem",
        index=IfcExpr("var", "pub"),
        expr=IfcExpr("var", "sec"),
    )
    v_ok_sec_store = checker.check(contract, ok_sec_store)
    ensure(v_ok_sec_store.accepted and v_ok_sec_store.constant_time, "public-indexed store to secret mem failed")

    ok_pub_store = IfcStmt(
        kind="store",
        target="pub_mem",
        index=IfcExpr("var", "pub"),
        expr=IfcExpr("add", args=(IfcExpr("var", "pub"), IfcExpr("const", value=1))),
    )
    v_ok_pub_store = checker.check(contract, ok_pub_store)
    ensure(v_ok_pub_store.accepted and v_ok_pub_store.constant_time, "public store to public mem failed")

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


def _ct_c11_oracle_replay() -> None:
    report = verify_ct_c11_oracle()
    ensure(report.get("freestanding_c11_checked") is True, "freestanding C11 check did not run")
    opts = report.get("optimizations")
    if not isinstance(opts, dict) or "-O0" not in opts or "-O2" not in opts:
        raise AssertionError(f"missing optimization results: {opts!r}")
    for opt in ("-O0", "-O2"):
        entry = opts[opt]
        ensure(isinstance(entry, dict) and entry.get("returncode") == 0, f"C11 oracle failed at {opt}: {entry!r}")
    faults = report.get("fault_controls")
    if not isinstance(faults, list) or len(faults) != 4:
        raise AssertionError(f"expected 4 fault controls, got {faults!r}")
    expected_macros = {
        "HF_IFC_FAULT_SECRET_BRANCH",
        "HF_IFC_FAULT_SECRET_LOAD_INDEX",
        "HF_IFC_FAULT_SECRET_STORE_ADDR",
        "HF_IFC_FAULT_SECRET_PUBLIC_MEM",
    }
    seen_macros: set[str] = set()
    seen_exits: set[int] = set()
    for fault in faults:
        ensure(isinstance(fault, dict) and fault.get("caught") is True, f"fault not caught: {fault!r}")
        macro = fault.get("macro")
        exit_code = fault.get("exit_code")
        ensure(isinstance(macro, str) and isinstance(exit_code, int) and exit_code != 0, f"bad fault entry: {fault!r}")
        seen_macros.add(macro)
        seen_exits.add(exit_code)
    ensure(seen_macros == expected_macros, f"unexpected fault macros: {seen_macros!r}")
    ensure(len(seen_exits) == 4, f"fault exit codes must be distinct: {seen_exits!r}")
    compcert = report.get("compcert_sail")
    if not isinstance(compcert, dict):
        raise TypeError(f"missing compcert_sail report: {report!r}")
    if compcert.get("available") is True:
        ensure(compcert.get("exit_code") == 0, f"CompCert 3.17 compile failed: {compcert!r}")


def cases() -> list[Case]:
    return [
        Case("Rocq RelationalIFC proofs under minimal CIC and rocqchk", _rocq_relational_ifc_proofs, lane="toolchain"),
        Case("product-program Gallina replay in Rocq and rocqchk", _product_program_rocq_replay, lane="toolchain"),
        Case("CT secret branch/index/repeat/store, direct leak, and declassify policy checks", _ifc_and_ct_refusals),
        Case("refuse malformed lowering, mislabeled regions and implicit index leaks", _lowering_refusals),
        Case("freestanding C11 CT/IFC oracle, 4 fault controls, and optional CompCert 3.17", _ct_c11_oracle_replay, lane="toolchain"),
    ]
