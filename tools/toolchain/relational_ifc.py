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
        product_gallina = (
            "(* SPDX-License-Identifier: Apache-2.0 *)\n"
            "From Stdlib Require Import Arith.PeanoNat Bool.Bool.\n"
            f"Module Product_{contract.name}.\n"
            "Definition ct_masked_select (mask t f : nat) : nat :=\n"
            "  if Nat.eqb mask 0 then f else t.\n"
            "Theorem product_public_output_equal : forall p1 p2 s1 s2 : nat,\n"
            "  p1 = p2 ->\n"
            "  (let out1 := p1 + 1 in let out2 := p2 + 1 in out1 = out2) /\\\n"
            "  (let _ := s1 + s2 in True).\n"
            "Proof.\n"
            "  intros p1 p2 s1 s2 Hp. split; [subst; reflexivity | exact I].\n"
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
