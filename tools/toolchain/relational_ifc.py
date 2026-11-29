# SPDX-License-Identifier: Apache-2.0
"""First-class relational contracts, constant-time IFC, and product-program builder (Q25eq)."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Literal

type SecLabel = Literal["Public", "Secret"]


@dataclass(frozen=True)
class IfcExpr:
    kind: Literal["const", "var", "add", "mask_select"]
    name: str = ""
    value: int = 0
    args: tuple[IfcExpr, ...] = ()


@dataclass(frozen=True)
class IfcStmt:
    kind: Literal["skip", "assign", "seq", "if", "load", "declassify"]
    target: str = ""
    expr: IfcExpr | None = None
    then_branch: IfcStmt | None = None
    else_branch: IfcStmt | None = None
    stmts: tuple[IfcStmt, ...] = ()
    policy_id: str = ""


@dataclass(frozen=True)
class RelationalContract:
    """Declares security labels, constant-time requirement, and authorized declassify policies."""

    name: str
    var_labels: dict[str, SecLabel]
    require_constant_time: bool = True
    allowed_policies: frozenset[str] = frozenset()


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
        if stmt.kind == "load":
            if stmt.expr is None:
                raise ValueError("load statement requires expr")
            return f"(RelationalIFC.SLoad {var_ids[stmt.target]} {self._compile_expr(stmt.expr, var_ids)} (fun k => k))"
        if stmt.expr is None:
            raise ValueError("declassify statement requires expr")
        return f"(RelationalIFC.SDeclassify {var_ids[stmt.target]} true {self._compile_expr(stmt.expr, var_ids)})"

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
        if stmt.kind == "load":
            if stmt.expr is None:
                raise ValueError("load statement requires expr")
            c_idx = self._compile_expr(stmt.expr, var_ids)
            return f"(RelationalIFC.{prefix}_Load prog_lbl RelationalIFC.{pc} {var_ids[stmt.target]} {c_idx} (fun k => k) eq_refl eq_refl)"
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
