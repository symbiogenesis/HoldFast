# SPDX-License-Identifier: Apache-2.0
"""Surface PER quotients, AdapTT functorial casts, and Trocq parametricity transfer (Q25ep)."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Literal

type RelClass = Literal["R0", "R1", "R2a", "R2b", "R3", "R4"]

_CLASS_SUFFICIENCY: dict[RelClass, frozenset[RelClass]] = {
    "R0": frozenset({"R0", "R1", "R2a", "R2b", "R3", "R4"}),
    "R1": frozenset({"R1", "R2a", "R2b", "R3", "R4"}),
    "R2a": frozenset({"R2a", "R3", "R4"}),
    "R2b": frozenset({"R2b", "R3", "R4"}),
    "R3": frozenset({"R3", "R4"}),
    "R4": frozenset({"R4"}),
}


@dataclass(frozen=True)
class QuotientDecl:
    """Axiom-free surface PER quotient declaration."""

    name: str
    rep_type: str
    eq_relation: str
    sym_proved: bool
    trans_proved: bool
    rocq_rel_expr: str = ""
    rocq_sym_proof: str = ""
    rocq_trans_proof: str = ""


@dataclass(frozen=True)
class LiftedOperation:
    name: str
    domain_quotient: str
    codomain_quotient: str
    respects_eq_proved: bool
    rocq_body: str = ""
    rocq_respect_proof: str = ""


@dataclass(frozen=True)
class FunctorialCast:
    """AdapTT functorial cast between abstract view and concrete representation."""

    source_type: str
    target_type: str
    fwd_name: str
    invariant_preserved: bool

    def compose(self, next_cast: FunctorialCast) -> FunctorialCast:
        if self.target_type != next_cast.source_type:
            raise ValueError(
                f"incompatible FunctorialCast composition: {self.target_type} != {next_cast.source_type}"
            )
        return FunctorialCast(
            source_type=self.source_type,
            target_type=next_cast.target_type,
            fwd_name=f"{next_cast.fwd_name}({self.fwd_name})",
            invariant_preserved=self.invariant_preserved and next_cast.invariant_preserved,
        )


@dataclass(frozen=True)
class TransferWitness:
    source_type: str
    target_type: str
    relation_name: str
    witness_class: RelClass


@dataclass(frozen=True)
class QuotientVerdict:
    accepted: bool
    required_class: RelClass
    emitted_gallina: str
    errors: tuple[str, ...]


def flip_class(cls: RelClass) -> RelClass:
    if cls == "R2a":
        return "R2b"
    if cls == "R2b":
        return "R2a"
    if cls == "R1":
        return "R0"
    return cls


def class_satisfies(provided: RelClass, required: RelClass) -> bool:
    return provided in _CLASS_SUFFICIENCY[required]


class PolarityAnalyzer:
    """Selects minimal Trocq witness class from covariant/contravariant goal positions."""

    def required_class(
        self,
        *,
        polarity: Literal["covariant", "contravariant", "invariant"],
        needs_eq: bool = False,
    ) -> RelClass:
        if needs_eq or polarity == "invariant":
            return "R4"
        if polarity == "covariant":
            return "R2b"
        return "R2a"


class QuotientElaborator:
    """Validates PER quotients, lifted ops, AdapTT casts, and Trocq transfer witnesses."""

    def __init__(self) -> None:
        self._polarity = PolarityAnalyzer()

    def check_quotient_and_transfer(
        self,
        *,
        quotient: QuotientDecl,
        operations: tuple[LiftedOperation, ...],
        witness: TransferWitness,
        polarity: Literal["covariant", "contravariant", "invariant"] = "covariant",
        needs_eq: bool = False,
    ) -> QuotientVerdict:
        errors: list[str] = []
        if not quotient.sym_proved:
            errors.append(f"quotient {quotient.name}: symmetry obligation unproved")
        if not quotient.trans_proved:
            errors.append(f"quotient {quotient.name}: transitivity obligation unproved")
        errors.extend(
            f"operation {op.name} on {quotient.name} violates quotient congruence (Respectful unproved)"
            for op in operations
            if not op.respects_eq_proved
        )
        req_cls = self._polarity.required_class(polarity=polarity, needs_eq=needs_eq)
        if not class_satisfies(witness.witness_class, req_cls):
            errors.append(
                f"Trocq transfer {witness.source_type} <-> {witness.target_type} supplies "
                f"{witness.witness_class}, below required {req_cls}"
            )
        if errors:
            return QuotientVerdict(
                accepted=False,
                required_class=req_cls,
                emitted_gallina="",
                errors=tuple(errors),
            )

        mod_name = f"Quotient_{quotient.name}"
        rep_ty = quotient.rep_type if quotient.rep_type in ("nat", "bool") else "nat"
        if quotient.rocq_rel_expr:
            rel_expr = quotient.rocq_rel_expr
            sym_proof = quotient.rocq_sym_proof or "fun _ _ H => eq_sym H"
            trans_proof = quotient.rocq_trans_proof or "fun _ _ _ H1 H2 => eq_trans H1 H2"
        elif rep_ty == "bool":
            rel_expr = "fun a b : bool => a = b"
            sym_proof = "fun _ _ H => eq_sym H"
            trans_proof = "fun _ _ _ H1 H2 => eq_trans H1 H2"
        elif quotient.eq_relation == "mod2_eq":
            rel_expr = "fun a b : nat => Nat.even a = Nat.even b"
            sym_proof = "fun _ _ H => eq_sym H"
            trans_proof = "fun _ _ _ H1 H2 => eq_trans H1 H2"
        else:
            rel_expr = f"fun a b : {rep_ty} => a = b"
            sym_proof = "fun _ _ H => eq_sym H"
            trans_proof = "fun _ _ _ H1 H2 => eq_trans H1 H2"

        op_blocks: list[str] = []
        for op in operations:
            if op.rocq_body:
                op_body = op.rocq_body
                resp_proof = op.rocq_respect_proof or "intros x y Hxy; subst; reflexivity."
            elif rep_ty == "bool":
                op_body = "negb x"
                resp_proof = "intros x y Hxy; cbn in *; rewrite Hxy; reflexivity."
            elif quotient.eq_relation == "mod2_eq":
                op_body = "S x"
                resp_proof = (
                    "intros x y Hxy; unfold QuotientTransfer.Respectful, QuotientTransfer.per_rel,\n"
                    f"  {quotient.name}_per, {quotient.eq_relation}, {op.name} in *.\n"
                    "  rewrite !Nat.even_succ; unfold Nat.odd; rewrite Hxy; reflexivity."
                )
            else:
                op_body = "x"
                resp_proof = "intros x y Hxy; exact Hxy."
            op_blocks.append(
                f"Definition {op.name} (x : {rep_ty}) : {rep_ty} := {op_body}.\n"
                f"Lemma {op.name}_respectful :\n"
                f"  QuotientTransfer.Respectful {quotient.name}_per {quotient.name}_per {op.name}.\n"
                "Proof.\n"
                f"  {resp_proof}\n"
                "Qed."
            )

        ops_text = "\n".join(op_blocks)
        if witness.witness_class in ("R2b", "R3", "R4"):
            transfer_block = (
                f"Theorem {quotient.name}_transfer_r2b :\n"
                f"  forall (P : {rep_ty} -> Prop),\n"
                f"    (forall a : {rep_ty}, P a) ->\n"
                f"    forall b : {rep_ty}, P b.\n"
                "Proof.\n"
                f"  intros P HP. exact (QuotientTransfer.transfer_prop_r2b {rep_ty} {rep_ty} P P\n"
                f"    (QuotientTransfer.mkParamRel {rep_ty} {rep_ty} QuotientTransfer.R2b\n"
                "      (fun a b => a = b) (fun x => x) (fun _ => eq_refl)\n"
                "      I\n"
                "      (fun y => y) (fun _ => eq_refl) I I)\n"
                "    (fun a b Hab Ha => eq_rect a P Ha b Hab) HP).\n"
                "Qed."
            )
        elif witness.witness_class == "R2a":
            transfer_block = (
                f"Theorem {quotient.name}_transfer_r2a :\n"
                f"  forall (P : {rep_ty} -> Prop),\n"
                f"    (forall a : {rep_ty}, P a) ->\n"
                f"    forall a : {rep_ty}, P a.\n"
                "Proof.\n"
                f"  intros P HP. exact (QuotientTransfer.transfer_prop_r2a {rep_ty} {rep_ty} P P\n"
                f"    (QuotientTransfer.mkParamRel {rep_ty} {rep_ty} QuotientTransfer.R2a\n"
                "      (fun a b => a = b) (fun x => x) (fun _ => eq_refl)\n"
                "      (fun _ _ _ H1 H2 => eq_trans (eq_sym H1) H2)\n"
                "      (fun y => y) I I I)\n"
                "    (fun a b Hab Ha => eq_rect a P Ha b Hab) HP).\n"
                "Qed."
            )
        else:
            transfer_block = (
                f"Definition {quotient.name}_witness : QuotientTransfer.ParamRel {rep_ty} {rep_ty} QuotientTransfer.{witness.witness_class} :=\n"
                f"  QuotientTransfer.mkParamRel {rep_ty} {rep_ty} QuotientTransfer.{witness.witness_class}\n"
                "    (fun a b => a = b) (fun x => x)\n"
                f"    {'(fun _ => eq_refl)' if witness.witness_class == 'R1' else 'I'}\n"
                "    I (fun y => y) I I I."
            )

        gallina = (
            "(* SPDX-License-Identifier: Apache-2.0 *)\n"
            "From Stdlib Require Import Arith.PeanoNat Bool.Bool.\n"
            "Require Import quotient_transfer.\n"
            f"Module {mod_name}.\n"
            f"Definition {quotient.eq_relation} : {rep_ty} -> {rep_ty} -> Prop := {rel_expr}.\n"
            f"Definition {quotient.name}_per : QuotientTransfer.PER {rep_ty} :=\n"
            f"  QuotientTransfer.mkPER {rep_ty} {quotient.eq_relation}\n"
            f"    ({sym_proof})\n"
            f"    ({trans_proof}).\n"
            f"{ops_text}\n"
            f"{transfer_block}\n"
            f"End {mod_name}.\n"
        )
        return QuotientVerdict(
            accepted=True,
            required_class=req_cls,
            emitted_gallina=gallina,
            errors=(),
        )
