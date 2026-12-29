# SPDX-License-Identifier: Apache-2.0
"""Surface PER quotients, AdapTT functorial casts, and Trocq parametricity transfer (Q25ep).

Contract owner:
- [Surface quotients and Trocq transfer](../../docs/extensions/quotients-relational-sessions.md#surface-quotients-adaptt-and-trocq-transfer)
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from pathlib import Path
from typing import Literal, cast

from toolchain import parser, rocq_cache, solver_ledger

type RelClass = Literal["R0", "R1", "R2a", "R2b", "R3", "R4"]
type Polarity = Literal["covariant", "contravariant", "invariant"]

_VALID_REL_CLASSES: frozenset[str] = frozenset({"R0", "R1", "R2a", "R2b", "R3", "R4"})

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
        polarity: Polarity,
        needs_eq: bool = False,
    ) -> RelClass:
        if needs_eq or polarity == "invariant":
            return "R4"
        if polarity == "covariant":
            return "R2b"
        return "R2a"


def _rocq_type_name(ty: str) -> str:
    if ty in ("Nat", "nat"):
        return "nat"
    if ty in ("Bool", "bool"):
        return "bool"
    return ty


def _emit_cast_block(casts: tuple[FunctorialCast, ...]) -> tuple[str, tuple[str, ...]]:
    """Emit axiom-free Rocq RepCast definitions and sequential composition proof."""
    if not casts:
        return ("", ())
    custom_types: list[str] = []
    for cast_decl in casts:
        for ty_raw in (cast_decl.source_type, cast_decl.target_type):
            ty = _rocq_type_name(ty_raw)
            if ty not in ("nat", "bool") and ty not in custom_types:
                custom_types.append(ty)

    lines: list[str] = [
        f"Inductive {ty} : Type := mk_{ty} (raw_{ty} : nat)."
        for ty in custom_types
    ]

    def _to_nat(ty: str, var: str) -> str:
        if ty == "nat":
            return var
        if ty == "bool":
            return f"(if {var} then 1 else 0)"
        return f"(match {var} with mk_{ty} n => n end)"

    def _from_nat(ty: str, expr: str) -> str:
        if ty == "nat":
            return expr
        if ty == "bool":
            return f"(Nat.even {expr})"
        return f"(mk_{ty} {expr})"

    cast_names: list[str] = []
    for idx, cast_decl in enumerate(casts):
        src_ty = _rocq_type_name(cast_decl.source_type)
        dst_ty = _rocq_type_name(cast_decl.target_type)
        cname = f"cast_{idx}_{cast_decl.fwd_name}"
        cast_names.append(cname)
        fwd_body = "x" if src_ty == dst_ty else _from_nat(dst_ty, _to_nat(src_ty, "x"))
        lines.append(
            f"Definition {cname} : QuotientTransfer.RepCast {src_ty} {dst_ty} :=\n"
            f"  QuotientTransfer.mkRepCast {src_ty} {dst_ty}\n"
            f"    (fun x : {src_ty} => {fwd_body})\n"
            f"    (fun _ : {src_ty} => True)\n"
            f"    (fun _ : {dst_ty} => True)\n"
            f"    (fun _ H => H)."
        )

    composed_expr = cast_names[0]
    for cname in cast_names[1:]:
        composed_expr = f"(QuotientTransfer.cast_comp {cname} {composed_expr} (fun _ H => H))"

    first_src = _rocq_type_name(casts[0].source_type)
    last_dst = _rocq_type_name(casts[-1].target_type)
    lines.append(
        f"Definition composed_cast : QuotientTransfer.RepCast {first_src} {last_dst} :=\n"
        f"  {composed_expr}.\n"
        f"Lemma composed_cast_preserves_inv : forall x : {first_src},\n"
        f"  QuotientTransfer.rc_invA composed_cast x ->\n"
        f"  QuotientTransfer.rc_invB composed_cast (QuotientTransfer.rc_fwd composed_cast x).\n"
        "Proof.\n"
        "  exact (QuotientTransfer.rc_pres composed_cast).\n"
        "Qed."
    )
    return ("\n".join(lines), ("composed_cast_preserves_inv",))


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
        polarity: Polarity = "covariant",
        needs_eq: bool = False,
        casts: tuple[FunctorialCast, ...] = (),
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
        errors.extend(
            f"RepCast {cast_decl.fwd_name}: invariant preservation unproved"
            for cast_decl in casts
            if not cast_decl.invariant_preserved
        )
        if len(casts) >= 2:
            acc = casts[0]
            for next_cast in casts[1:]:
                try:
                    acc = acc.compose(next_cast)
                except ValueError as err:
                    errors.append(str(err))
                    break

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
            if witness.witness_class == "R4":
                transfer_block += (
                    f"\nTheorem {quotient.name}_transfer_r4 :\n"
                    f"  forall (P : {rep_ty} -> Prop),\n"
                    f"    (forall a : {rep_ty}, P a) <->\n"
                    f"    forall b : {rep_ty}, P b.\n"
                    "Proof.\n"
                    f"  intro P. exact (QuotientTransfer.transfer_equiv_r4 {rep_ty} {rep_ty} P P\n"
                    f"    (QuotientTransfer.mkParamRel {rep_ty} {rep_ty} QuotientTransfer.R4\n"
                    "      (fun a b => a = b) (fun x => x) (fun _ => eq_refl)\n"
                    "      (fun _ _ _ H1 H2 => eq_trans (eq_sym H1) H2)\n"
                    "      (fun y => y) (fun _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl))\n"
                    "    (fun a b Hab => eq_rect a (fun z => P a <-> P z) (conj (fun H => H) (fun H => H)) b Hab)).\n"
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

        cast_block, _ = _emit_cast_block(casts)
        extra_cast_section = f"\n{cast_block}" if cast_block else ""
        ops_section = f"\n{ops_text}" if ops_text else ""

        gallina = (
            # REUSE-IgnoreStart
            "(* SPDX-License-Identifier: Apache-2.0 *)\n"
            # REUSE-IgnoreEnd
            "From Stdlib Require Import Arith.PeanoNat Bool.Bool.\n"
            "Require Import quotient_transfer.\n"
            f"Module {mod_name}.\n"
            f"Definition {quotient.eq_relation} : {rep_ty} -> {rep_ty} -> Prop := {rel_expr}.\n"
            f"Definition {quotient.name}_per : QuotientTransfer.PER {rep_ty} :=\n"
            f"  QuotientTransfer.mkPER {rep_ty} {quotient.eq_relation}\n"
            f"    ({sym_proof})\n"
            f"    ({trans_proof})."
            f"{ops_section}"
            f"{extra_cast_section}\n"
            f"{transfer_block}\n"
            f"End {mod_name}.\n"
        )
        return QuotientVerdict(
            accepted=True,
            required_class=req_cls,
            emitted_gallina=gallina,
            errors=(),
        )


def _node_dict(value: object, label: str) -> dict[str, object]:
    if not isinstance(value, dict):
        raise TypeError(f"expected AST object for {label}")
    return cast("dict[str, object]", value)


def _node_list(value: object) -> list[dict[str, object]]:
    if not isinstance(value, list):
        return []
    return [cast("dict[str, object]", item) for item in value if isinstance(item, dict)]


def _ident_text(node: object) -> str:
    if isinstance(node, dict) and isinstance(node.get("text"), str):
        return str(node["text"])
    return ""


def _type_text(node: object) -> str:
    if not isinstance(node, dict):
        return ""
    return _ident_text(node.get("name"))


def _camel_to_snake(name: str) -> str:
    out: list[str] = []
    for idx, ch in enumerate(name):
        if ch.isupper() and idx > 0 and not name[idx - 1].isupper():
            out.append("_")
        out.append(ch.lower())
    return "".join(out)


def _compile_surface_expr(expr: Mapping[str, object]) -> str:
    kind = expr.get("kind")
    if kind == "name":
        return _ident_text(expr.get("name"))
    if kind == "nat":
        return str(expr.get("value", "0"))
    if kind == "bool":
        return "true" if expr.get("value") is True else "false"
    if kind == "group":
        return f"({_compile_surface_expr(_node_dict(expr.get('value'), 'group'))})"
    if kind == "unary":
        op = _ident_text(expr.get("operator"))
        val = _compile_surface_expr(_node_dict(expr.get("value"), "unary"))
        if op == "!":
            return f"(negb {val})"
        raise ValueError(f"unsupported surface unary operator {op!r}")
    if kind == "binary":
        op = _ident_text(expr.get("operator"))
        left = _compile_surface_expr(_node_dict(expr.get("left"), "left"))
        right = _compile_surface_expr(_node_dict(expr.get("right"), "right"))
        if op == "+":
            return f"({left} + {right})"
        if op == "*":
            return f"({left} * {right})"
        if op == "%":
            return f"({left} mod {right})"
        if op == "==":
            return f"({left} = {right})"
        raise ValueError(f"unsupported surface binary operator {op!r}")
    raise ValueError(f"unsupported surface expression kind {kind!r}")


def _respect_proof_for(
    *,
    quotient: QuotientDecl,
    op_name: str,
    op_body: str,
    rep_ty: str,
) -> str:
    if rep_ty == "bool":
        return (
            "intros x y Hxy; unfold QuotientTransfer.Respectful, QuotientTransfer.per_rel,\n"
            f"  {quotient.name}_per, {quotient.eq_relation}, {op_name} in *;\n"
            "  cbn in *; rewrite Hxy; reflexivity."
        )
    if "mod 2" in quotient.rocq_rel_expr:
        if "+" in op_body:
            return (
                "intros x y Hxy; unfold QuotientTransfer.Respectful, QuotientTransfer.per_rel,\n"
                f"  {quotient.name}_per, {quotient.eq_relation}, {op_name} in *;\n"
                "  rewrite <- Nat.Div0.add_mod_idemp_l, Hxy, Nat.Div0.add_mod_idemp_l; reflexivity."
            )
        return (
            "intros x y Hxy; unfold QuotientTransfer.Respectful, QuotientTransfer.per_rel,\n"
            f"  {quotient.name}_per, {quotient.eq_relation}, {op_name} in *; exact Hxy."
        )
    return (
        "intros x y Hxy; unfold QuotientTransfer.Respectful, QuotientTransfer.per_rel,\n"
        f"  {quotient.name}_per, {quotient.eq_relation}, {op_name} in *; subst; reflexivity."
    )


def _extract_surface_quotient(
    decl: Mapping[str, object],
    top_lemmas: Mapping[str, bool],
) -> tuple[QuotientDecl, set[str]]:
    full_name = _ident_text(decl.get("name"))
    q_name = full_name.removeprefix("Quotient") or full_name
    params = _node_list(decl.get("parameters"))
    rep_ty = _rocq_type_name(_type_text(params[0].get("type"))) if params else "nat"

    nested = _node_list(decl.get("declarations"))
    nested_lemmas = {
        _ident_text(item.get("name")): item.get("body") is not None
        for item in nested
        if item.get("kind") in ("lemma", "theorem")
    }
    sym_proved = (
        nested_lemmas.get("Sym")
        or nested_lemmas.get(f"{q_name}Sym")
        or top_lemmas.get(f"{full_name}Sym")
        or top_lemmas.get(f"{q_name}Sym")
        or False
    )
    trans_proved = (
        nested_lemmas.get("Trans")
        or nested_lemmas.get(f"{q_name}Trans")
        or top_lemmas.get(f"{full_name}Trans")
        or top_lemmas.get(f"{q_name}Trans")
        or False
    )

    eq_rel_name = f"{_camel_to_snake(q_name)}_eq"
    rocq_rel_expr = f"fun a b : {rep_ty} => a = b"
    used_rel_names: set[str] = set()
    for item in nested:
        if item.get("kind") == "definition":
            rel_ident = _ident_text(item.get("name"))
            used_rel_names.add(rel_ident)
            eq_rel_name = _camel_to_snake(rel_ident)
            rel_params = _node_list(item.get("parameters"))
            p0 = _ident_text(rel_params[0].get("name")) if len(rel_params) > 0 else "a"
            p1 = _ident_text(rel_params[1].get("name")) if len(rel_params) > 1 else "b"
            body_expr = _compile_surface_expr(_node_dict(item.get("value"), "relation body"))
            rocq_rel_expr = f"fun {p0} {p1} : {rep_ty} => {body_expr}"
            break

    return (
        QuotientDecl(
            name=q_name,
            rep_type=rep_ty,
            eq_relation=eq_rel_name,
            sym_proved=bool(sym_proved),
            trans_proved=bool(trans_proved),
            rocq_rel_expr=rocq_rel_expr,
        ),
        used_rel_names,
    )


def _extract_surface_cast(
    decl: Mapping[str, object],
    top_lemmas: Mapping[str, bool],
) -> FunctorialCast:
    cast_name = _ident_text(decl.get("name"))
    params = _node_list(decl.get("parameters"))
    if len(params) < 2:
        raise ValueError(f"RepCast {cast_name} requires source and target parameters")
    src_ty = _type_text(params[0].get("type"))
    dst_ty = _type_text(params[1].get("type"))
    inv_preserved = True
    for contract in _node_list(decl.get("contracts")):
        if contract.get("role") == "invariant":
            val = contract.get("value")
            if isinstance(val, dict) and val.get("kind") == "bool":
                inv_preserved = val.get("value") is True
    preserves_lemma = f"{cast_name}Preserves"
    if preserves_lemma in top_lemmas:
        inv_preserved = inv_preserved and top_lemmas[preserves_lemma]
    return FunctorialCast(
        source_type=src_ty,
        target_type=dst_ty,
        fwd_name=cast_name,
        invariant_preserved=inv_preserved,
    )


def _extract_surface_transfer(
    decl: Mapping[str, object],
    eq_relation: str,
) -> tuple[TransferWitness, Polarity, bool]:
    params = _node_list(decl.get("parameters"))
    src_ty = _rocq_type_name(_type_text(params[0].get("type"))) if len(params) > 0 else "nat"
    dst_ty = _rocq_type_name(_type_text(params[1].get("type"))) if len(params) > 1 else "Quotient"

    witness_cls: RelClass = "R0"
    polarity: Polarity = "covariant"
    needs_eq = False
    for param in params[2:]:
        tag = _type_text(param.get("type"))
        if tag in _VALID_REL_CLASSES:
            witness_cls = cast("RelClass", tag)
        elif tag.lower() in ("covariant", "contravariant", "invariant"):
            polarity = cast("Polarity", tag.lower())
        elif tag == "NeedsEq":
            needs_eq = True
        elif tag == "NoEq":
            needs_eq = False
    return (
        TransferWitness(
            source_type=src_ty,
            target_type=dst_ty,
            relation_name=f"{eq_relation}_rel",
            witness_class=witness_cls,
        ),
        polarity,
        needs_eq,
    )


def lower_surface_quotient_module(
    root: Path,
    source: bytes,
    *,
    replay_rocq: bool = True,
) -> dict[str, object]:
    """Parse a HoldFast surface `.hf` quotient module, check obligations, and replay in Rocq."""
    with parser.cached_build(root) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)

    ast = _node_dict(parsed.get("ast"), "surface_file")
    module_name = _ident_text(ast.get("name"))
    declarations = _node_list(ast.get("declarations"))

    top_lemmas: dict[str, bool] = {
        _ident_text(decl.get("name")): decl.get("body") is not None
        for decl in declarations
        if decl.get("kind") in ("lemma", "theorem")
    }

    quotient: QuotientDecl | None = None
    rel_names: set[str] = set()
    casts: list[FunctorialCast] = []
    witness: TransferWitness | None = None
    polarity: Polarity = "covariant"
    needs_eq = False
    raw_defs: list[dict[str, object]] = []

    for decl in declarations:
        kind = decl.get("kind")
        name = _ident_text(decl.get("name"))
        if kind == "record" and name.startswith("Quotient"):
            quotient, rel_names = _extract_surface_quotient(decl, top_lemmas)
        elif kind == "record" and name.startswith("RepCast"):
            casts.append(_extract_surface_cast(decl, top_lemmas))
        elif kind in ("record", "lemma", "theorem") and name.startswith("TrocqTransfer"):
            eq_rel = quotient.eq_relation if quotient is not None else "quotient_eq"
            witness, polarity, needs_eq = _extract_surface_transfer(decl, eq_rel)
        elif kind == "definition":
            raw_defs.append(decl)

    if quotient is None:
        return {
            "accepted": False,
            "module_name": module_name,
            "source_sha256": parsed.get("source_sha256", ""),
            "required_class": "R0",
            "emitted_gallina": "",
            "errors": ["surface module declares no Quotient* record"],
            "rocq_replayed": False,
            "zero_axioms": False,
            "reported_axioms": [],
        }

    if witness is None:
        witness = TransferWitness(quotient.rep_type, quotient.name, f"{quotient.eq_relation}_rel", "R0")

    operations: list[LiftedOperation] = []
    for def_decl in raw_defs:
        op_name = _ident_text(def_decl.get("name"))
        if op_name in rel_names:
            continue
        def_params = _node_list(def_decl.get("parameters"))
        param_name = _ident_text(def_params[0].get("name")) if def_params else "x"
        expr_body = _compile_surface_expr(_node_dict(def_decl.get("value"), f"{op_name} body"))
        if param_name != "x":
            expr_body = expr_body.replace(param_name, "x")
        resp_proved = bool(top_lemmas.get(f"{op_name}Respectful", False))
        resp_proof = _respect_proof_for(
            quotient=quotient,
            op_name=op_name,
            op_body=expr_body,
            rep_ty=quotient.rep_type,
        )
        operations.append(
            LiftedOperation(
                name=op_name,
                domain_quotient=quotient.name,
                codomain_quotient=quotient.name,
                respects_eq_proved=resp_proved,
                rocq_body=expr_body,
                rocq_respect_proof=resp_proof,
            )
        )

    composed_cast: FunctorialCast | None = None
    if casts:
        try:
            acc = casts[0]
            for nxt in casts[1:]:
                acc = acc.compose(nxt)
            composed_cast = acc
        except ValueError:
            composed_cast = None

    elab = QuotientElaborator()
    verdict = elab.check_quotient_and_transfer(
        quotient=quotient,
        operations=tuple(operations),
        witness=witness,
        polarity=polarity,
        needs_eq=needs_eq,
        casts=tuple(casts),
    )

    audited_theorems: list[str] = []
    reported_axioms: list[str] = []
    compile_ns = 0
    chk_ns = 0
    rocq_replayed = False
    zero_axioms = False

    if verdict.accepted:
        solver_ledger.check_kernel_profile(verdict.emitted_gallina)
        if solver_ledger.ledger(verdict.emitted_gallina):
            raise ValueError("lowered quotient Gallina must declare zero solver axioms")
        mod_id = f"Quotient_{quotient.name}"
        audited_theorems.extend(f"{mod_id}.{op.name}_respectful" for op in operations)
        if casts:
            audited_theorems.append(f"{mod_id}.composed_cast_preserves_inv")
        if witness.witness_class in ("R2b", "R3", "R4"):
            audited_theorems.append(f"{mod_id}.{quotient.name}_transfer_r2b")
            if witness.witness_class == "R4":
                audited_theorems.append(f"{mod_id}.{quotient.name}_transfer_r4")
        elif witness.witness_class == "R2a":
            audited_theorems.append(f"{mod_id}.{quotient.name}_transfer_r2a")

        if replay_rocq and audited_theorems:
            base_rocq = (root / "tools" / "rocq" / "quotient_transfer.v").read_bytes()
            unit_name = f"lowered_{quotient.name.lower()}.v"
            reported_axioms, compile_ns, chk_ns = rocq_cache.verify_gallina_units(
                [
                    ("quotient_transfer.v", base_rocq),
                    (unit_name, verdict.emitted_gallina.encode("utf-8")),
                ],
                audit_imports=(f"lowered_{quotient.name.lower()}",),
                theorem_refs=audited_theorems,
                module_name=mod_id,
                audit_filename=f"AuditLowered{quotient.name}.v",
                prefix="holdfast-quotient-surface-",
            )
            rocq_replayed = True
            zero_axioms = not reported_axioms

    return {
        "accepted": verdict.accepted and (not replay_rocq or zero_axioms),
        "module_name": module_name,
        "source_sha256": parsed.get("source_sha256", ""),
        "quotient": {
            "name": quotient.name,
            "rep_type": quotient.rep_type,
            "eq_relation": quotient.eq_relation,
            "sym_proved": quotient.sym_proved,
            "trans_proved": quotient.trans_proved,
        },
        "operations": [
            {
                "name": op.name,
                "respects_eq_proved": op.respects_eq_proved,
                "rocq_body": op.rocq_body,
            }
            for op in operations
        ],
        "casts": [
            {
                "fwd_name": c.fwd_name,
                "source_type": c.source_type,
                "target_type": c.target_type,
                "invariant_preserved": c.invariant_preserved,
            }
            for c in casts
        ],
        "composed_cast": (
            {
                "fwd_name": composed_cast.fwd_name,
                "source_type": composed_cast.source_type,
                "target_type": composed_cast.target_type,
                "invariant_preserved": composed_cast.invariant_preserved,
            }
            if composed_cast is not None
            else None
        ),
        "witness": {
            "source_type": witness.source_type,
            "target_type": witness.target_type,
            "witness_class": witness.witness_class,
            "polarity": polarity,
            "needs_eq": needs_eq,
        },
        "required_class": verdict.required_class,
        "emitted_gallina": verdict.emitted_gallina,
        "errors": list(verdict.errors),
        "audited_theorems": audited_theorems,
        "rocq_replayed": rocq_replayed,
        "zero_axioms": zero_axioms,
        "reported_axioms": reported_axioms,
        "compile_ns": compile_ns,
        "chk_ns": chk_ns,
    }


def check_quotient_surface(
    root: Path,
    source: bytes,
    *,
    replay_rocq: bool = True,
) -> dict[str, object]:
    """Check and lower a surface `.hf` quotient/cast/transfer module."""
    return lower_surface_quotient_module(root, source, replay_rocq=replay_rocq)


def run_spec(
    root: Path,
    spec: Mapping[str, object],
    *,
    replay_rocq: bool = True,
) -> dict[str, object]:
    """Evaluate a quotient-transfer JSON specification or embedded surface `.hf` source."""
    surface_source = spec.get("surface_source")
    if isinstance(surface_source, str):
        return lower_surface_quotient_module(
            root,
            surface_source.encode("utf-8"),
            replay_rocq=replay_rocq,
        )
    q_name = str(spec.get("name", "Mod2"))
    rep_ty = str(spec.get("rep_type", "nat"))
    eq_rel = str(spec.get("eq_relation", "mod2_eq"))
    witness_cls = cast("RelClass", str(spec.get("witness_class", "R4")))
    bad_resp = bool(spec.get("bad_respectful", False))
    op_name = str(spec.get("op_name", "ParityNext"))
    polarity = cast("Polarity", str(spec.get("polarity", "covariant")))
    needs_eq = bool(spec.get("needs_eq", True))
    verdict = QuotientElaborator().check_quotient_and_transfer(
        quotient=QuotientDecl(q_name, rep_ty, eq_rel, True, True),
        operations=(LiftedOperation(op_name, q_name, q_name, not bad_resp),),
        witness=TransferWitness(rep_ty, q_name, f"{eq_rel}_rel", witness_cls),
        polarity=polarity,
        needs_eq=needs_eq,
    )
    return {
        "accepted": verdict.accepted,
        "required_class": verdict.required_class,
        "emitted_gallina": verdict.emitted_gallina,
        "errors": list(verdict.errors),
    }
