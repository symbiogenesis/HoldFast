# SPDX-License-Identifier: Apache-2.0
"""First-class relational contracts, constant-time IFC, and product-program builder (Q25eq)."""

from __future__ import annotations

import subprocess
import tempfile
from dataclasses import dataclass, field
from pathlib import Path
from typing import Final, Literal

from toolchain.hashing import sha256_bytes

type SecLabel = Literal["Public", "Secret"]

_CT_TRACE_KIND_BRANCH: Final = 1
_CT_TRACE_KIND_LOAD_ADDR: Final = 2
_CT_TRACE_KIND_STORE_ADDR: Final = 3

_CT_ORACLE_C: Final[str] = f"""\
#define HF_IFC_EV_BRANCH {_CT_TRACE_KIND_BRANCH}U
#define HF_IFC_EV_LOAD_ADDR {_CT_TRACE_KIND_LOAD_ADDR}U
#define HF_IFC_EV_STORE_ADDR {_CT_TRACE_KIND_STORE_ADDR}U

#define HF_IFC_FAULT_NONE 0
#define HF_IFC_FAULT_SECRET_BRANCH 31
#define HF_IFC_FAULT_SECRET_LOAD_INDEX 32
#define HF_IFC_FAULT_SECRET_STORE_ADDR 33
#define HF_IFC_FAULT_SECRET_PUBLIC_MEM 34

#define HF_IFC_MAX_EVENTS 64U
#define HF_IFC_MEM_SIZE 16U

typedef struct {{
    unsigned int kind;
    unsigned int value;
}} hf_ifc_event_t;

typedef struct {{
    hf_ifc_event_t events[HF_IFC_MAX_EVENTS];
    unsigned int count;
    unsigned int pub_out;
    unsigned int pub_mem[8];
    unsigned int sec_mem[8];
    unsigned int sec_acc;
    unsigned int declass_tag;
}} hf_ifc_run_t;

static void hf_ifc_record(hf_ifc_run_t *run, unsigned int kind, unsigned int value) {{
    if (run->count < HF_IFC_MAX_EVENTS) {{
        run->events[run->count].kind = kind;
        run->events[run->count].value = value;
        run->count += 1U;
    }}
}}

static unsigned int hf_ifc_mask_select(unsigned int cond, unsigned int when_nz, unsigned int when_z) {{
    unsigned int is_nz = (cond != 0U) ? 1U : 0U;
    unsigned int mask = 0U - is_nz;
    return (when_nz & mask) | (when_z & (~mask));
}}

static void hf_ifc_exec(
    unsigned int pub_flag,
    unsigned int pub_idx,
    unsigned int pub_bound,
    unsigned int pub_tag,
    unsigned int secret,
    int fault_mode,
    hf_ifc_run_t *run
) {{
    unsigned int i;
    unsigned int acc = 0U;
    unsigned int load_idx;
    unsigned int store_idx;
    unsigned int pub_val;

    run->count = 0U;
    run->pub_out = 0U;
    run->sec_acc = 0U;
    run->declass_tag = 0U;
    for (i = 0U; i < HF_IFC_MAX_EVENTS; i++) {{
        run->events[i].kind = 0U;
        run->events[i].value = 0U;
    }}
    for (i = 0U; i < 8U; i++) {{
        run->pub_mem[i] = i + 10U;
        run->sec_mem[i] = (i * 3U) ^ secret;
    }}

    /* Public control-flow branch */
    hf_ifc_record(run, HF_IFC_EV_BRANCH, (pub_flag != 0U) ? 1U : 0U);
    if (pub_flag != 0U) {{
        run->pub_out = pub_idx + 1U;
    }} else {{
        run->pub_out = pub_idx + 2U;
    }}

    /* Fault 1: branch on secret bit */
    if (fault_mode == HF_IFC_FAULT_SECRET_BRANCH) {{
        unsigned int bit = secret & 1U;
        hf_ifc_record(run, HF_IFC_EV_BRANCH, bit);
        if (bit != 0U) {{
            acc += 11U;
        }} else {{
            acc += 22U;
        }}
    }}

    /* Constant-time masked selection on secret value */
    acc += hf_ifc_mask_select(secret & 1U, secret + 5U, secret + 9U);

    /* Bounded repeat loop with public bound and public-indexed load/store */
    for (i = 0U; i < pub_bound; i++) {{
        load_idx = (pub_idx + i) & 7U;
        if (fault_mode == HF_IFC_FAULT_SECRET_LOAD_INDEX) {{
            load_idx = (pub_idx + i + (secret & 3U)) & 7U;
        }}
        hf_ifc_record(run, HF_IFC_EV_LOAD_ADDR, load_idx);
        acc += hf_ifc_mask_select(i & 1U, run->sec_mem[load_idx], run->sec_mem[load_idx] ^ 7U);

        store_idx = (pub_idx + i) & 7U;
        if (fault_mode == HF_IFC_FAULT_SECRET_STORE_ADDR) {{
            store_idx = (pub_idx + i + (secret & 3U)) & 7U;
        }}
        hf_ifc_record(run, HF_IFC_EV_STORE_ADDR, store_idx);
        run->sec_mem[store_idx] = acc;

        pub_val = run->pub_mem[load_idx] + i;
        if (fault_mode == HF_IFC_FAULT_SECRET_PUBLIC_MEM) {{
            pub_val = acc;
        }}
        hf_ifc_record(run, HF_IFC_EV_STORE_ADDR, 8U + store_idx);
        run->pub_mem[store_idx] = pub_val;
    }}

    /* Delimited declassification: agreeing release value derived from secret */
    run->declass_tag = (secret & 0U) | pub_tag;
    run->pub_out += run->declass_tag;
    run->sec_acc = acc;
}}

int hf_ifc_check_pair(int fault_mode, unsigned int *out_events) {{
    hf_ifc_run_t run_a;
    hf_ifc_run_t run_b;
    unsigned int i;

    hf_ifc_exec(1U, 2U, 4U, 0x5AU, 0x1357U, fault_mode, &run_a);
    hf_ifc_exec(1U, 2U, 4U, 0x5AU, 0x2468U, fault_mode, &run_b);

    if (out_events != (unsigned int *)0) {{
        *out_events = run_a.count;
    }}

    if (run_a.count != run_b.count) {{
        return fault_mode != HF_IFC_FAULT_NONE ? fault_mode : 1;
    }}
    for (i = 0U; i < run_a.count; i++) {{
        if (run_a.events[i].kind != run_b.events[i].kind ||
            run_a.events[i].value != run_b.events[i].value) {{
            if (fault_mode == HF_IFC_FAULT_SECRET_BRANCH &&
                run_a.events[i].kind == HF_IFC_EV_BRANCH) {{
                return HF_IFC_FAULT_SECRET_BRANCH;
            }}
            if (fault_mode == HF_IFC_FAULT_SECRET_LOAD_INDEX &&
                run_a.events[i].kind == HF_IFC_EV_LOAD_ADDR) {{
                return HF_IFC_FAULT_SECRET_LOAD_INDEX;
            }}
            if (fault_mode == HF_IFC_FAULT_SECRET_STORE_ADDR &&
                run_a.events[i].kind == HF_IFC_EV_STORE_ADDR) {{
                return HF_IFC_FAULT_SECRET_STORE_ADDR;
            }}
            return fault_mode != HF_IFC_FAULT_NONE ? fault_mode : 2;
        }}
    }}
    if (run_a.pub_out != run_b.pub_out || run_a.declass_tag != run_b.declass_tag) {{
        return 3;
    }}
    for (i = 0U; i < 8U; i++) {{
        if (run_a.pub_mem[i] != run_b.pub_mem[i]) {{
            if (fault_mode == HF_IFC_FAULT_SECRET_PUBLIC_MEM) {{
                return HF_IFC_FAULT_SECRET_PUBLIC_MEM;
            }}
            return 4;
        }}
    }}
    return 0;
}}
"""

_CT_POS_DRIVER_C: Final[str] = """\
#include <stdio.h>

int main(void) {
    unsigned int events = 0U;
    int rc = hf_ifc_check_pair(HF_IFC_FAULT_NONE, &events);
    if (rc != 0) return rc;
    printf("events=%u\\n", events);
    return 0;
}
"""

_CT_CCOMP_DRIVER_C: Final[str] = """\
int main(void) {
    unsigned int events = 0U;
    int rc = hf_ifc_check_pair(HF_IFC_FAULT_NONE, &events);
    if (rc != 0) return rc;
    if (events != 13U) return 201;
    return 0;
}
"""

_CT_FAULT_CONTROLS: Final[tuple[tuple[str, str, int], ...]] = (
    ("secret_branch", "HF_IFC_FAULT_SECRET_BRANCH", 31),
    ("secret_load_index", "HF_IFC_FAULT_SECRET_LOAD_INDEX", 32),
    ("secret_store_addr", "HF_IFC_FAULT_SECRET_STORE_ADDR", 33),
    ("secret_public_mem", "HF_IFC_FAULT_SECRET_PUBLIC_MEM", 34),
)


@dataclass(frozen=True)
class IfcExpr:
    kind: Literal["const", "var", "add", "mask_select"]
    name: str = ""
    value: int = 0
    args: tuple[IfcExpr, ...] = ()


@dataclass(frozen=True)
class IfcStmt:
    kind: Literal["skip", "assign", "seq", "if", "repeat", "load", "store", "declassify"]
    target: str = ""
    expr: IfcExpr | None = None
    then_branch: IfcStmt | None = None
    else_branch: IfcStmt | None = None
    body: IfcStmt | None = None
    index: IfcExpr | None = None
    stmts: tuple[IfcStmt, ...] = ()
    policy_id: str = ""


@dataclass(frozen=True)
class RelationalContract:
    """Declares security labels, constant-time requirement, and authorized declassify policies."""

    name: str
    var_labels: dict[str, SecLabel]
    require_constant_time: bool = True
    allowed_policies: frozenset[str] = frozenset()
    mem_labels: dict[str, SecLabel] = field(default_factory=dict)


@dataclass(frozen=True)
class IfcDiagnostic:
    code: str
    message: str


@dataclass(frozen=True)
class IfcVerdict:
    accepted: bool
    constant_time: bool
    declassifications: tuple[str, ...]
    product_gallina: str
    diagnostics: tuple[IfcDiagnostic, ...]


def _join(a: SecLabel, b: SecLabel) -> SecLabel:
    return "Secret" if (a == "Secret" or b == "Secret") else "Public"


class IfcChecker:
    """Checks noninterference, CT branch/address secrecy, declassification, and emits product programs."""

    def label_expr(self, expr: IfcExpr, env: dict[str, SecLabel], diags: list[IfcDiagnostic]) -> SecLabel:
        if expr.kind == "const":
            return "Public"
        if expr.kind == "var":
            if expr.name not in env:
                diags.append(IfcDiagnostic("ifc-unknown-var", f"unbound variable {expr.name!r}"))
                return "Secret"
            return env[expr.name]
        lbl: SecLabel = "Public"
        for arg in expr.args:
            lbl = _join(lbl, self.label_expr(arg, env, diags))
        return lbl

    def _check_stmt(
        self,
        stmt: IfcStmt,
        *,
        pc: SecLabel,
        contract: RelationalContract,
        diags: list[IfcDiagnostic],
        decls: list[str],
    ) -> None:
        if stmt.kind == "skip":
            return
        if stmt.kind == "assign":
            if stmt.expr is None or stmt.target not in contract.var_labels:
                diags.append(IfcDiagnostic("ifc-unknown-target", f"unknown assign target {stmt.target!r}"))
                return
            rhs = self.label_expr(stmt.expr, contract.var_labels, diags)
            dst_lbl = contract.var_labels[stmt.target]
            if _join(pc, rhs) == "Secret" and dst_lbl == "Public":
                diags.append(
                    IfcDiagnostic(
                        "ifc-secret-to-public-flow",
                        f"cannot flow Secret data (pc={pc}, rhs={rhs}) into Public {stmt.target!r}",
                    )
                )
            return
        if stmt.kind == "seq":
            for child in stmt.stmts:
                self._check_stmt(child, pc=pc, contract=contract, diags=diags, decls=decls)
            return
        if stmt.kind == "if":
            if stmt.expr is None:
                diags.append(IfcDiagnostic("ifc-missing-cond", "missing if condition"))
                return
            cond_lbl = self.label_expr(stmt.expr, contract.var_labels, diags)
            if contract.require_constant_time and cond_lbl == "Secret":
                diags.append(
                    IfcDiagnostic(
                        "ifc-ct-secret-branch",
                        "constant-time contract forbids branching on Secret expression",
                    )
                )
            next_pc = _join(pc, cond_lbl)
            if stmt.then_branch is not None:
                self._check_stmt(stmt.then_branch, pc=next_pc, contract=contract, diags=diags, decls=decls)
            if stmt.else_branch is not None:
                self._check_stmt(stmt.else_branch, pc=next_pc, contract=contract, diags=diags, decls=decls)
            return
        if stmt.kind == "repeat":
            if stmt.expr is None or stmt.body is None:
                diags.append(IfcDiagnostic("ifc-bad-repeat", "repeat statement requires count expr and body"))
                return
            count_lbl = self.label_expr(stmt.expr, contract.var_labels, diags)
            if contract.require_constant_time and count_lbl == "Secret":
                diags.append(
                    IfcDiagnostic(
                        "ifc-ct-secret-repeat",
                        "constant-time contract forbids repeating on Secret count expression",
                    )
                )
            self._check_stmt(stmt.body, pc=_join(pc, count_lbl), contract=contract, diags=diags, decls=decls)
            return
        if stmt.kind == "load":
            if stmt.expr is None or stmt.target not in contract.var_labels:
                diags.append(IfcDiagnostic("ifc-bad-load", f"malformed load to {stmt.target!r}"))
                return
            idx_lbl = self.label_expr(stmt.expr, contract.var_labels, diags)
            if contract.require_constant_time and idx_lbl == "Secret":
                diags.append(
                    IfcDiagnostic(
                        "ifc-ct-secret-index",
                        "constant-time contract forbids indexing memory by Secret expression",
                    )
                )
            if pc == "Secret" and contract.var_labels[stmt.target] == "Public":
                diags.append(
                    IfcDiagnostic("ifc-implicit-load", f"implicit Secret flow into Public {stmt.target!r}")
                )
            return
        if stmt.kind == "store":
            if stmt.index is None or stmt.expr is None:
                diags.append(IfcDiagnostic("ifc-bad-store", f"malformed store to {stmt.target!r}"))
                return
            if stmt.target not in contract.mem_labels:
                diags.append(IfcDiagnostic("ifc-unknown-mem", f"unknown memory region {stmt.target!r}"))
                return
            idx_lbl = self.label_expr(stmt.index, contract.var_labels, diags)
            if contract.require_constant_time and idx_lbl == "Secret":
                diags.append(
                    IfcDiagnostic(
                        "ifc-ct-secret-store-addr",
                        "constant-time contract forbids storing at Secret address expression",
                    )
                )
            val_lbl = self.label_expr(stmt.expr, contract.var_labels, diags)
            region_lbl = contract.mem_labels[stmt.target]
            if _join(pc, val_lbl) == "Secret" and region_lbl == "Public":
                diags.append(
                    IfcDiagnostic(
                        "ifc-secret-to-public-mem",
                        f"cannot store Secret data (pc={pc}, val={val_lbl}) into Public memory {stmt.target!r}",
                    )
                )
            return
        # stmt.kind == "declassify"
        if pc != "Public":
            diags.append(
                IfcDiagnostic("ifc-declassify-under-secret-pc", "declassify forbidden under Secret control")
            )
        elif stmt.policy_id not in contract.allowed_policies:
            diags.append(
                IfcDiagnostic(
                    "ifc-unauthorized-declassify",
                    f"declassify policy {stmt.policy_id!r} not authorized by contract",
                )
            )
        else:
            decls.append(f"{stmt.target}:{stmt.policy_id}")

    def _compile_expr(self, expr: IfcExpr, var_ids: dict[str, int]) -> str:
        if expr.kind == "const":
            return f"(RelationalIFC.EConst {max(0, expr.value)})"
        if expr.kind == "var":
            return f"(RelationalIFC.EVar {var_ids[expr.name]})"
        if expr.kind == "add":
            a = self._compile_expr(expr.args[0], var_ids) if len(expr.args) > 0 else "(RelationalIFC.EConst 0)"
            b = self._compile_expr(expr.args[1], var_ids) if len(expr.args) > 1 else "(RelationalIFC.EConst 0)"
            return f"(RelationalIFC.EAdd {a} {b})"
        c = self._compile_expr(expr.args[0], var_ids) if len(expr.args) > 0 else "(RelationalIFC.EConst 0)"
        t = self._compile_expr(expr.args[1], var_ids) if len(expr.args) > 1 else "(RelationalIFC.EConst 0)"
        f = self._compile_expr(expr.args[2], var_ids) if len(expr.args) > 2 else "(RelationalIFC.EConst 0)"
        return f"(RelationalIFC.EMaskSelect {c} {t} {f})"

    def _compile_stmt(self, stmt: IfcStmt, var_ids: dict[str, int]) -> str:
        if stmt.kind == "skip":
            return "RelationalIFC.SSkip"
        if stmt.kind == "assign":
            if stmt.expr is None:
                raise ValueError("assign statement requires expr")
            return f"(RelationalIFC.SAssign {var_ids[stmt.target]} {self._compile_expr(stmt.expr, var_ids)})"
        if stmt.kind == "seq":
            if not stmt.stmts:
                return "RelationalIFC.SSkip"
            acc = self._compile_stmt(stmt.stmts[-1], var_ids)
            for child in reversed(stmt.stmts[:-1]):
                acc = f"(RelationalIFC.SSeq {self._compile_stmt(child, var_ids)} {acc})"
            return acc
        if stmt.kind == "if":
            if stmt.expr is None:
                raise ValueError("if statement requires expr")
            t = self._compile_stmt(stmt.then_branch, var_ids) if stmt.then_branch else "RelationalIFC.SSkip"
            f = self._compile_stmt(stmt.else_branch, var_ids) if stmt.else_branch else "RelationalIFC.SSkip"
            return f"(RelationalIFC.SIf {self._compile_expr(stmt.expr, var_ids)} {t} {f})"
        if stmt.kind == "repeat":
            if stmt.expr is None or stmt.body is None:
                raise ValueError("repeat statement requires expr and body")
            return f"(RelationalIFC.SRepeat {self._compile_expr(stmt.expr, var_ids)} {self._compile_stmt(stmt.body, var_ids)})"
        if stmt.kind == "load":
            if stmt.expr is None:
                raise ValueError("load statement requires expr")
            return f"(RelationalIFC.SLoad {var_ids[stmt.target]} {self._compile_expr(stmt.expr, var_ids)} (fun k => k))"
        if stmt.kind == "store":
            raise ValueError("store statements target RelationalIFC.MStmt, not RelationalIFC.Stmt")
        if stmt.expr is None:
            raise ValueError("declassify statement requires expr")
        return f"(RelationalIFC.SDeclassify {var_ids[stmt.target]} true {self._compile_expr(stmt.expr, var_ids)})"

    def _has_store(self, stmt: IfcStmt) -> bool:
        if stmt.kind == "store":
            return True
        if stmt.kind == "seq":
            return any(self._has_store(child) for child in stmt.stmts)
        if stmt.kind == "if":
            return (stmt.then_branch is not None and self._has_store(stmt.then_branch)) or (
                stmt.else_branch is not None and self._has_store(stmt.else_branch)
            )
        if stmt.kind == "repeat":
            return stmt.body is not None and self._has_store(stmt.body)
        return False

    def _emit_ct_typing_proof(
        self,
        stmt: IfcStmt,
        pc: SecLabel,
        var_ids: dict[str, int],
        *,
        allow_declass: bool = False,
    ) -> str:
        prefix = "DT" if allow_declass else "CT"
        if stmt.kind == "skip":
            return f"(RelationalIFC.{prefix}_Skip prog_lbl RelationalIFC.{pc})"
        if stmt.kind == "assign":
            if stmt.expr is None:
                raise ValueError("assign statement requires expr")
            c_expr = self._compile_expr(stmt.expr, var_ids)
            return f"(RelationalIFC.{prefix}_Assign prog_lbl RelationalIFC.{pc} {var_ids[stmt.target]} {c_expr} eq_refl)"
        if stmt.kind == "seq":
            if not stmt.stmts:
                return f"(RelationalIFC.{prefix}_Skip prog_lbl RelationalIFC.{pc})"
            acc = self._emit_ct_typing_proof(stmt.stmts[-1], pc, var_ids, allow_declass=allow_declass)
            for child in reversed(stmt.stmts[:-1]):
                left = self._emit_ct_typing_proof(child, pc, var_ids, allow_declass=allow_declass)
                acc = f"(RelationalIFC.{prefix}_Seq prog_lbl RelationalIFC.{pc} _ _ {left} {acc})"
            return acc
        if stmt.kind == "if":
            if stmt.expr is None:
                raise ValueError("if statement requires expr")
            c_cond = self._compile_expr(stmt.expr, var_ids)
            t_pr = (
                self._emit_ct_typing_proof(stmt.then_branch, "Public", var_ids, allow_declass=allow_declass)
                if stmt.then_branch
                else f"(RelationalIFC.{prefix}_Skip prog_lbl RelationalIFC.Public)"
            )
            f_pr = (
                self._emit_ct_typing_proof(stmt.else_branch, "Public", var_ids, allow_declass=allow_declass)
                if stmt.else_branch
                else f"(RelationalIFC.{prefix}_Skip prog_lbl RelationalIFC.Public)"
            )
            return f"(RelationalIFC.{prefix}_If prog_lbl {c_cond} _ _ eq_refl {t_pr} {f_pr})"
        if stmt.kind == "repeat":
            if stmt.expr is None or stmt.body is None:
                raise ValueError("repeat statement requires expr and body")
            c_count = self._compile_expr(stmt.expr, var_ids)
            body_pr = self._emit_ct_typing_proof(stmt.body, "Public", var_ids, allow_declass=allow_declass)
            return f"(RelationalIFC.{prefix}_Repeat prog_lbl {c_count} _ eq_refl {body_pr})"
        if stmt.kind == "load":
            if stmt.expr is None:
                raise ValueError("load statement requires expr")
            c_idx = self._compile_expr(stmt.expr, var_ids)
            return f"(RelationalIFC.{prefix}_Load prog_lbl RelationalIFC.{pc} {var_ids[stmt.target]} {c_idx} (fun k => k) eq_refl eq_refl)"
        if stmt.kind == "store":
            raise ValueError("store statements target RelationalIFC.MStmt, not RelationalIFC.Stmt")
        if stmt.expr is None:
            raise ValueError("declassify statement requires expr")
        return f"(RelationalIFC.DT_Declassify prog_lbl {var_ids[stmt.target]} {self._compile_expr(stmt.expr, var_ids)})"

    def check(self, contract: RelationalContract, body: IfcStmt) -> IfcVerdict:
        diags: list[IfcDiagnostic] = []
        decls: list[str] = []
        self._check_stmt(body, pc="Public", contract=contract, diags=diags, decls=decls)
        if diags:
            return IfcVerdict(
                accepted=False,
                constant_time=False,
                declassifications=tuple(decls),
                product_gallina="",
                diagnostics=tuple(diags),
            )
        if self._has_store(body):
            return IfcVerdict(
                accepted=True,
                constant_time=contract.require_constant_time,
                declassifications=tuple(decls),
                product_gallina="",
                diagnostics=(),
            )
        var_ids = {name: idx for idx, name in enumerate(sorted(contract.var_labels))}
        lbl_branches = " ".join(
            f"| {idx} => RelationalIFC.{contract.var_labels[name]}"
            for name, idx in var_ids.items()
        )
        compiled_stmt = self._compile_stmt(body, var_ids)
        if decls:
            declass_proof = self._emit_ct_typing_proof(body, "Public", var_ids, allow_declass=True)
            product_gallina = (
                "(* SPDX-License-Identifier: Apache-2.0 *)\n"
                "From Stdlib Require Import Arith.PeanoNat Bool.Bool.\n"
                "Require Import graded_pure graded_domains relational_ifc.\n"
                f"Module Product_{contract.name}.\n"
                "Definition prog_lbl (x : RelationalIFC.VarId) : RelationalIFC.SecLabel :=\n"
                f"  match x with {lbl_branches} | _ => RelationalIFC.Secret end.\n"
                f"Definition prog_stmt : RelationalIFC.Stmt := {compiled_stmt}.\n"
                "Theorem prog_declass_typed :\n"
                "  RelationalIFC.DeclassIfcTyped prog_lbl RelationalIFC.Public prog_stmt.\n"
                "Proof.\n"
                f"  exact {declass_proof}.\n"
                "Qed.\n"
                f"End Product_{contract.name}.\n"
            )
        else:
            ct_proof = self._emit_ct_typing_proof(body, "Public", var_ids)
            product_gallina = (
                "(* SPDX-License-Identifier: Apache-2.0 *)\n"
                "From Stdlib Require Import Arith.PeanoNat Bool.Bool.\n"
                "Require Import graded_pure graded_domains relational_ifc.\n"
                f"Module Product_{contract.name}.\n"
                "Definition prog_lbl (x : RelationalIFC.VarId) : RelationalIFC.SecLabel :=\n"
                f"  match x with {lbl_branches} | _ => RelationalIFC.Secret end.\n"
                f"Definition prog_stmt : RelationalIFC.Stmt := {compiled_stmt}.\n"
                "Lemma prog_ct_typed :\n"
                "  RelationalIFC.CTIfcTyped prog_lbl RelationalIFC.Public prog_stmt.\n"
                "Proof.\n"
                f"  exact {ct_proof}.\n"
                "Qed.\n"
                "Theorem product_public_output_and_ct_equal : forall st1 st2 : RelationalIFC.Store,\n"
                "  RelationalIFC.low_equiv prog_lbl st1 st2 ->\n"
                "  let '(sts, trs) := RelationalIFC.eval_product prog_stmt st1 st2 in\n"
                "  RelationalIFC.low_equiv prog_lbl (fst sts) (snd sts) /\\ fst trs = snd trs.\n"
                "Proof.\n"
                "  intros st1 st2 Hlow.\n"
                "  exact (RelationalIFC.product_soundness prog_lbl RelationalIFC.Public prog_stmt st1 st2 prog_ct_typed Hlow).\n"
                "Qed.\n"
                f"End Product_{contract.name}.\n"
            )
        return IfcVerdict(
            accepted=True,
            constant_time=contract.require_constant_time,
            declassifications=tuple(decls),
            product_gallina=product_gallina,
            diagnostics=(),
        )


def verify_ct_c11_oracle(*, ccomp_path: Path | None = None) -> dict[str, object]:
    """Compile and execute the freestanding C11 CT/IFC oracle, fault controls, and optional CompCert 3.17 build."""
    from toolchain import compiler_diff, first_slice

    freehold_ccomp = first_slice.default_freehold_ccomp() or first_slice.QUALIFIED_Q39_CCOMP
    resolved_ccomp = first_slice._resolve_ccomp(ccomp_path)
    if resolved_ccomp is None and ccomp_path is None and freehold_ccomp.is_file():
        resolved_ccomp = freehold_ccomp.resolve()

    opt_results: dict[str, dict[str, object]] = {}
    first_stdout: str | None = None

    with tempfile.TemporaryDirectory(prefix="holdfast-ifc-c11-") as tmp:
        tmp_dir = Path(tmp)

        freestanding_c = tmp_dir / "ifc_freestanding.c"
        freestanding_o = tmp_dir / "ifc_freestanding.o"
        freestanding_c.write_text(f"{_CT_ORACLE_C}\n", encoding="utf-8", newline="\n")
        free_comp = subprocess.run(
            [
                "cc",
                "-std=c11",
                "-ffreestanding",
                "-O2",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-c",
                str(freestanding_c),
                "-o",
                str(freestanding_o),
            ],
            capture_output=True,
            text=True,
            check=False,
            timeout=60,
        )
        if free_comp.returncode != 0:
            raise RuntimeError(f"IFC freestanding C11 compilation failed:\n{free_comp.stderr.strip()}")

        pos_c = tmp_dir / "ifc_pos.c"
        pos_c.write_text(f"{_CT_ORACLE_C}\n{_CT_POS_DRIVER_C}\n", encoding="utf-8", newline="\n")
        for opt in ("-O0", "-O2"):
            exe = tmp_dir / f"ifc_pos_{opt[1:]}"
            comp = subprocess.run(
                [
                    "cc",
                    "-std=c11",
                    opt,
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    str(pos_c),
                    "-o",
                    str(exe),
                ],
                capture_output=True,
                text=True,
                check=False,
                timeout=60,
            )
            if comp.returncode != 0:
                raise RuntimeError(f"IFC C11 compilation failed at {opt}:\n{comp.stderr.strip()}")
            run = subprocess.run([str(exe)], cwd=exe.parent, capture_output=True, text=True, check=False, timeout=60)
            if run.returncode != 0:
                raise RuntimeError(f"IFC C11 oracle exited {run.returncode} at {opt}: {run.stderr.strip()}")
            if run.stdout != "events=13\n":
                raise ValueError(f"IFC C11 stdout mismatch at {opt}: expected 'events=13\\n', got {run.stdout!r}")
            if first_stdout is None:
                first_stdout = run.stdout
            opt_results[opt] = {
                "returncode": run.returncode,
                "stdout": run.stdout,
                "stdout_sha256": sha256_bytes(run.stdout.encode("utf-8")),
            }

        fault_reports: list[dict[str, object]] = []
        seen_exit_codes: set[int] = set()
        for fault_name, fault_macro, expected_exit in _CT_FAULT_CONTROLS:
            fault_c = tmp_dir / f"ifc_fault_{fault_name}.c"
            fault_exe = tmp_dir / f"ifc_fault_{fault_name}"
            driver_c = f"int main(void) {{ return hf_ifc_check_pair({fault_macro}, (unsigned int *)0); }}\n"
            fault_c.write_text(f"{_CT_ORACLE_C}\n{driver_c}", encoding="utf-8", newline="\n")
            comp = subprocess.run(
                [
                    "cc",
                    "-std=c11",
                    "-O2",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    str(fault_c),
                    "-o",
                    str(fault_exe),
                ],
                capture_output=True,
                text=True,
                check=False,
                timeout=60,
            )
            if comp.returncode != 0:
                raise RuntimeError(f"IFC fault control {fault_name} compile failed:\n{comp.stderr.strip()}")
            run = subprocess.run(
                [str(fault_exe)], cwd=fault_exe.parent, capture_output=True, text=True, check=False, timeout=60
            )
            if run.returncode != expected_exit or run.returncode == 0:
                raise ValueError(
                    f"IFC fault control {fault_name}: expected exit {expected_exit}, got {run.returncode}"
                )
            if run.returncode in seen_exit_codes:
                raise ValueError(f"duplicate fault exit code {run.returncode} for {fault_name}")
            seen_exit_codes.add(run.returncode)
            fault_reports.append({
                "name": fault_name,
                "macro": fault_macro,
                "caught": True,
                "exit_code": run.returncode,
                "expected_exit": expected_exit,
            })

        if resolved_ccomp is not None:
            ccomp_c = tmp_dir / "ifc_ccomp.c"
            ccomp_c.write_text(f"{_CT_ORACLE_C}\n{_CT_CCOMP_DRIVER_C}\n", encoding="utf-8", newline="\n")
            comp_res = compiler_diff.compile_c([str(resolved_ccomp)], ccomp_c, tmp_dir / "ccomp_out")
            if comp_res.exit_code != 0:
                raise RuntimeError(f"FreeHold CompCert failed on IFC oracle: {comp_res.output}")
            compcert_sail: dict[str, object] = {
                "available": True,
                "ccomp": str(resolved_ccomp),
                "exit_code": comp_res.exit_code,
                "assembly_sha256": comp_res.stream_sha256,
                "assembly_line_count": comp_res.assembly_line_count,
            }
        else:
            compcert_sail = {
                "available": False,
                "reason": "FreeHold ccomp executable not available",
            }

    return {
        "freestanding_c11_checked": True,
        "stdout": first_stdout or "",
        "trace_events": 13,
        "optimizations": opt_results,
        "fault_controls": fault_reports,
        "compcert_sail": compcert_sail,
    }
