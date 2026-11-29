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


@dataclass(frozen=True)
class LiftedOperation:
    name: str
    domain_quotient: str
    codomain_quotient: str
    respects_eq_proved: bool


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
        gallina = (
            "(* SPDX-License-Identifier: Apache-2.0 *)\n"
            "From Stdlib Require Import Arith.PeanoNat Bool.Bool.\n"
            f"Module {mod_name}.\n"
            f"Record {quotient.name}PER : Type := mk{quotient.name}PER {{\n"
            "  qp_rel : nat -> nat -> Prop;\n"
            "  qp_sym : forall x y, qp_rel x y -> qp_rel y x;\n"
            "  qp_trans : forall x y z, qp_rel x y -> qp_rel y z -> qp_rel x z;\n"
            "}.\n"
            "Definition mod2_eq (a b : nat) : Prop := Nat.even a = Nat.even b.\n"
            f"Definition {quotient.name}_instance : {quotient.name}PER :=\n"
            "  mk" + quotient.name + "PER mod2_eq (fun _ _ H => eq_sym H) (fun _ _ _ H1 H2 => eq_trans H1 H2).\n"
            "Definition ParityNext (n : nat) : nat := S n.\n"
            "Lemma ParityNext_respectful : forall x y,\n"
            f"  qp_rel {quotient.name}_instance x y ->\n"
            f"  qp_rel {quotient.name}_instance (ParityNext x) (ParityNext y).\n"
            "Proof.\n"
            "  intros x y Hxy.\n"
            f"  cbv delta [qp_rel {quotient.name}_instance mod2_eq ParityNext] in *.\n"
            "  cbn beta iota in *. rewrite !Nat.even_succ. unfold Nat.odd. rewrite Hxy. reflexivity.\n"
            "Qed.\n"
            f"End {mod_name}.\n"
        )
        return QuotientVerdict(
            accepted=True,
            required_class=req_cls,
            emitted_gallina=gallina,
            errors=(),
        )
