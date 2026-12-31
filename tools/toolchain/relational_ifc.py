# SPDX-License-Identifier: Apache-2.0
"""First-class relational contracts, constant-time IFC, and product-program builder (Q25eq)."""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Final, Literal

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
    region: str = ""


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
    lowering_gallina: str = ""


def _join(a: SecLabel, b: SecLabel) -> SecLabel:
    return "Secret" if (a == "Secret" or b == "Secret") else "Public"


class IfcChecker:
    """Checks noninterference, CT branch/address secrecy, declassification, and emits product programs."""

    def label_expr(self, expr: IfcExpr, env: dict[str, SecLabel], diags: list[IfcDiagnostic]) -> SecLabel:
        arity = {"const": 0, "var": 0, "add": 2, "mask_select": 3}.get(expr.kind)
        if len(expr.args) != arity:
            diags.append(IfcDiagnostic("ifc-invalid-expression", f"invalid operands for {expr.kind!r}"))
            return "Secret"
        if expr.kind == "const":
            if type(expr.value) is not int or expr.value < 0:
                diags.append(IfcDiagnostic("ifc-invalid-constant", "expected a natural number"))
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
            region = contract.mem_labels.get(stmt.region) if stmt.region else "Public"
            if region is None:
                diags.append(IfcDiagnostic("ifc-unknown-mem", f"unknown memory region {stmt.region!r}"))
                return
            if contract.var_labels[stmt.target] == "Public" and pc == "Secret":
                diags.append(
                    IfcDiagnostic("ifc-implicit-load", f"implicit Secret flow into Public {stmt.target!r}")
                )
            elif contract.var_labels[stmt.target] == "Public" and _join(idx_lbl, region) == "Secret":
                diags.append(IfcDiagnostic("ifc-secret-load", "Secret index or contents in Public load"))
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
            if _join(_join(pc, idx_lbl), val_lbl) == "Secret" and region_lbl == "Public":
                diags.append(
                    IfcDiagnostic(
                        "ifc-secret-to-public-mem",
                        f"cannot store Secret data (pc={pc}, val={val_lbl}) into Public memory {stmt.target!r}",
                    )
                )
            return
        if stmt.expr is None or stmt.target not in contract.var_labels:
            diags.append(IfcDiagnostic("ifc-invalid-statement", f"malformed {stmt.kind!r} statement"))
            return
        self.label_expr(stmt.expr, contract.var_labels, diags)
        if pc != "Public":
            diags.append(
                IfcDiagnostic("ifc-declassify-under-secret-pc", "declassify forbidden under Secret control")
            )
        elif not stmt.policy_id or stmt.policy_id not in contract.allowed_policies:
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
            return f"(RelationalIFC.EConst {expr.value})"
        if expr.kind == "var":
            return f"(RelationalIFC.EVar {var_ids[expr.name]})"
        op = "EAdd" if expr.kind == "add" else "EMaskSelect"
        args = " ".join(self._compile_expr(arg, var_ids) for arg in expr.args)
        return f"(RelationalIFC.{op} {args})"

    def _compile_stmt(
        self, stmt: IfcStmt, var_ids: dict[str, int], regions: dict[str, int] | None = None,
    ) -> str:
        prefix = "RelationalIFC.S" if regions is None else "RelationalIFC.MS"

        def child(s: IfcStmt | None) -> str:
            return self._compile_stmt(s, var_ids, regions) if s is not None else f"{prefix}Skip"

        if stmt.kind == "skip":
            return f"{prefix}Skip"
        if stmt.kind == "assign":
            if stmt.expr is None:
                raise ValueError("assign statement requires expr")
            return f"({prefix}Assign {var_ids[stmt.target]} {self._compile_expr(stmt.expr, var_ids)})"
        if stmt.kind == "seq":
            if not stmt.stmts:
                return f"{prefix}Skip"
            acc = child(stmt.stmts[-1])
            for part in reversed(stmt.stmts[:-1]):
                acc = f"({prefix}Seq {child(part)} {acc})"
            return acc
        if stmt.kind == "if":
            if stmt.expr is None:
                raise ValueError("if statement requires expr")
            t, f = child(stmt.then_branch), child(stmt.else_branch)
            return f"({prefix}If {self._compile_expr(stmt.expr, var_ids)} {t} {f})"
        if stmt.kind == "repeat":
            if stmt.expr is None or stmt.body is None:
                raise ValueError("repeat statement requires expr and body")
            return f"({prefix}Repeat {self._compile_expr(stmt.expr, var_ids)} {child(stmt.body)})"
        if stmt.kind == "load":
            if stmt.expr is None:
                raise ValueError("load statement requires expr")
            if regions is not None:
                addr = f"(address regions {regions[stmt.region]} {self._compile_expr(stmt.expr, var_ids)})"
                return f"({prefix}Load {var_ids[stmt.target]} {addr})"
            return f"(RelationalIFC.SLoad {var_ids[stmt.target]} {self._compile_expr(stmt.expr, var_ids)} (fun k => k))"
        if stmt.kind == "store":
            if regions is None or stmt.index is None or stmt.expr is None:
                raise ValueError("store requires a memory region, index and value")
            addr = f"(address regions {regions[stmt.target]} {self._compile_expr(stmt.index, var_ids)})"
            return f"({prefix}Store {addr} {self._compile_expr(stmt.expr, var_ids)})"
        if stmt.expr is None:
            raise ValueError("declassify statement requires expr")
        return f"(RelationalIFC.SDeclassify {var_ids[stmt.target]} true {self._compile_expr(stmt.expr, var_ids)})"

    def _uses_regions(self, stmt: IfcStmt) -> bool:
        if stmt.kind == "store" or (stmt.kind == "load" and stmt.region):
            return True
        if stmt.kind == "seq":
            return any(self._uses_regions(child) for child in stmt.stmts)
        if stmt.kind == "if":
            return (stmt.then_branch is not None and self._uses_regions(stmt.then_branch)) or (
                stmt.else_branch is not None and self._uses_regions(stmt.else_branch)
            )
        if stmt.kind == "repeat":
            return stmt.body is not None and self._uses_regions(stmt.body)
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

    def _lowering_certificate(
        self, contract: RelationalContract, body: IfcStmt, var_ids: dict[str, int], labels: str,
    ) -> str:
        regions = {name: i for i, name in enumerate(["", *sorted(contract.mem_labels)])}
        banks = "; ".join(contract.mem_labels[name] if name else "Public" for name in regions)
        stmt = self._compile_stmt(body, var_ids, regions)
        # REUSE-IgnoreStart
        header = "(* SPDX-License-Identifier: Apache-2.0 *)\n"
        # REUSE-IgnoreEnd
        return header + rf"""From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
Require Import relational_ifc relational_ifc_lowering.
Import ListNotations RelationalIFC IfcLowering.
Module Lowering_{contract.name}.
Definition labels (x : VarId) : SecLabel :=
  match x with {labels} | _ => Secret end.
Definition regions : list SecLabel := [{banks}].
Definition program : MStmt := {stmt}.
Definition code := lower labels program.
Lemma checked : MCTTyped labels (region_labels regions) Public program.
Proof.
  unfold program. repeat first [
    apply load_region; [apply Nat.ltb_lt; reflexivity | reflexivity | reflexivity]
  | apply save_region; [apply Nat.ltb_lt; reflexivity | reflexivity | reflexivity]
  | apply MCT_Assign; reflexivity
  | apply MCT_If; [reflexivity | |]
  | apply MCT_Repeat; [reflexivity |]
  | apply MCT_Seq
  | apply MCT_Skip ].
Qed.
Theorem target_typed : Typed (region_labels regions) code.
Proof. exact (lower_typed _ _ _ _ checked). Qed.
Theorem one_run : forall f st m, represents labels f st ->
  omni (structured code) f m (fun r =>
    refines labels r (eval_mstmt st m program) /\
    same (region_labels regions) r
      (run code (redact f) (redact_mem (region_labels regions) m))).
Proof. exact (single_run_certificate _ _ _ _ _ checked (structured_realizes code)). Qed.
Theorem product : forall f m g w, agrees f g -> mem_low_equiv (region_labels regions) m w ->
  omni (structured code) f m (fun r => omni (structured code) g w (same (region_labels regions) r)).
Proof. exact (all_outcomes_product _ _ _ _ _ checked (structured_realizes code)). Qed.
End Lowering_{contract.name}.
"""

    def check(self, contract: RelationalContract, body: IfcStmt) -> IfcVerdict:
        diags: list[IfcDiagnostic] = []
        decls: list[str] = []
        if not re.fullmatch(r"[A-Za-z0-9_]+", contract.name):
            diags.append(IfcDiagnostic("ifc-invalid-name", "expected an ASCII identifier suffix"))
        for name, label in (*contract.var_labels.items(), *contract.mem_labels.items()):
            if not name or label not in ("Public", "Secret"):
                diags.append(IfcDiagnostic("ifc-invalid-label", f"invalid name or label at {name!r}"))
        self._check_stmt(body, pc="Public", contract=contract, diags=diags, decls=decls)
        if diags:
            return IfcVerdict(
                accepted=False,
                constant_time=False,
                declassifications=tuple(decls),
                product_gallina="",
                diagnostics=tuple(diags),
            )
        var_ids = {name: idx for idx, name in enumerate(sorted(contract.var_labels))}
        lbl_branches = " ".join(
            f"| {idx} => RelationalIFC.{contract.var_labels[name]}"
            for name, idx in var_ids.items()
        )
        lowering = ""
        if contract.require_constant_time and not decls:
            lowering = self._lowering_certificate(contract, body, var_ids, lbl_branches)
        if not contract.require_constant_time or self._uses_regions(body):
            return IfcVerdict(
                accepted=True,
                constant_time=contract.require_constant_time,
                declassifications=tuple(decls),
                product_gallina="",
                diagnostics=(),
                lowering_gallina=lowering,
            )
        compiled_stmt = self._compile_stmt(body, var_ids)
        if decls:
            declass_proof = self._emit_ct_typing_proof(body, "Public", var_ids, allow_declass=True)
            product_gallina = (
                # REUSE-IgnoreStart
                "(* SPDX-License-Identifier: Apache-2.0 *)\n"
                # REUSE-IgnoreEnd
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
                "Theorem released_program : forall st1 st2,\n"
                "  RelationalIFC.low_equiv prog_lbl st1 st2 ->\n"
                "  RelationalIFC.DeclassAgree prog_lbl prog_stmt st1 st2 ->\n"
                "  RelationalIFC.low_equiv prog_lbl (fst (RelationalIFC.eval_stmt st1 prog_stmt))\n"
                "    (fst (RelationalIFC.eval_stmt st2 prog_stmt)) /\\\n"
                "  snd (RelationalIFC.eval_stmt st1 prog_stmt) = snd (RelationalIFC.eval_stmt st2 prog_stmt).\n"
                "Proof. intros. apply RelationalIFC.declassify_program_noninterference;\n"
                "  first [exact prog_declass_typed | assumption]. Qed.\n"
                f"End Product_{contract.name}.\n"
            )
        else:
            ct_proof = self._emit_ct_typing_proof(body, "Public", var_ids)
            product_gallina = (
                # REUSE-IgnoreStart
                "(* SPDX-License-Identifier: Apache-2.0 *)\n"
                # REUSE-IgnoreEnd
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
            lowering_gallina=lowering,
        )


def stateful_example() -> IfcStmt:
    """Exercise both banks and both memory labels with a public trip count."""
    secret, index = IfcExpr("var", "sec"), IfcExpr("var", "pub")
    selection = IfcExpr("mask_select", args=(secret, index, IfcExpr("const")))
    body = IfcStmt("seq", stmts=(
        IfcStmt("store", target="private", index=index, expr=selection),
        IfcStmt("load", target="sec", region="private", expr=index),
        IfcStmt("if", expr=index,
                then_branch=IfcStmt("store", target="visible", index=index, expr=index),
                else_branch=IfcStmt("load", target="pub", region="visible", expr=index)),
        IfcStmt("assign", target="pub", expr=IfcExpr("add", args=(index, IfcExpr("const", value=1)))),
    ))
    return IfcStmt("repeat", expr=index, body=body)


def check_with_replay(root: Path, contract: RelationalContract, statement: IfcStmt, *, replay: bool) -> dict[str, object]:
    """Replay the structured program generated from this exact input."""
    from toolchain import rocq_cache, solver_ledger
    from toolchain.hashing import sha256_bytes

    verdict = IfcChecker().check(contract, statement)
    report: dict[str, object] = {
        "accepted": verdict.accepted,
        "constant_time": verdict.constant_time,
        "diagnostics": [diagnostic.message for diagnostic in verdict.diagnostics],
        "declassifications": list(verdict.declassifications),
        "rocq_replayed": False,
    }
    if not replay or not verdict.accepted:
        return report
    if not verdict.lowering_gallina:
        raise ValueError("IFC lowering replay requires constant-time checking without declassification")
    units = [
        (name, (root / "tools" / "rocq" / name).read_bytes())
        for name in ("graded_pure.v", "graded_domains.v", "relational_ifc.v", "relational_ifc_lowering.v")
    ]
    units.append(("ifc_checked.v", verdict.lowering_gallina.encode("utf-8")))
    for name, source in units:
        if solver_ledger.ledger(source.decode("utf-8")):
            raise ValueError(f"unexpected assumptions in {name}")
    refs = [f"Lowering_{contract.name}.{name}" for name in ("target_typed", "one_run", "product")]
    axioms, _, _ = rocq_cache.verify_gallina_units(
        units, audit_imports=("ifc_checked",), theorem_refs=refs,
        module_name="IfcChecked", audit_filename="AuditIFCChecked.v", prefix="holdfast-ifc-check-",
    )
    if axioms:
        raise ValueError(f"IFC kernel audit reported assumptions: {axioms}")
    report.update(
        rocq_replayed=True, endpoint="structured-blocks", binary_admitted=False,
        units_sha256={name: sha256_bytes(source) for name, source in units},
        theorem_refs=refs, rocqchk_axioms=axioms,
    )
    return report


def verify_ct_c11_oracle(*, ccomp_path: Path | None = None) -> dict[str, object]:
    """Compile and execute the freestanding C11 CT/IFC oracle, fault controls, and optional CompCert 3.17 build."""
    from toolchain import c11_oracle, env

    resolved_ccomp = env.resolve_ccomp(ccomp_path)

    return c11_oracle.replay(
        label="IFC",
        stem="ifc",
        prefix="holdfast-ifc-c11-",
        oracle=_CT_ORACLE_C,
        positive_driver=_CT_POS_DRIVER_C,
        expected_stdout="events=13\n",
        controls=_CT_FAULT_CONTROLS,
        fault_body=lambda macro: f"return hf_ifc_check_pair({macro}, (unsigned int *)0);",
        ccomp=resolved_ccomp,
        ccomp_driver=_CT_CCOMP_DRIVER_C,
        trace_events=13,
    )
