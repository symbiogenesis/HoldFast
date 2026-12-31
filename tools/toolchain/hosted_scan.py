# SPDX-License-Identifier: Apache-2.0
"""Induction for least admissible natural states reached by ordered scans."""

from toolchain import CheckedSource, ast, gallina_module_name
from toolchain.hosted import _identifier


def ordered_scan(checked: CheckedSource, *, source_unit: str, property_unit: str,
                 property_module: str, proof_module: str, step: str) -> str:
    """Check the ordered scan protocol against the supplied scalar laws."""
    declarations = {item.name.text: item for item in checked.module.declarations}

    def arity(name: str, result: str = "bool") -> int:
        item = declarations.get(_identifier(name))
        if (not isinstance(item, ast.Function) or item.is_const or item.const_parameters
                or item.result != result or any(kind != "Nat" for _, kind in item.parameters)):
            raise ValueError(f"expected {name} to take natural arguments and return {result}")
        return len(item.parameters)

    context = arity("Valid") - 1
    width = arity(step, "Nat") - context - 1
    if not 1 <= context <= 8 or not 1 <= width <= 8:
        raise ValueError("expected one to eight fields each for context and item")
    count = 1 + context + width
    for name, size in (("Ordered", 2 * width), ("Clear", count), ("Progress", count),
                       ("Minimal", count + 1), ("Stable", count + width),
                       ("Accept", context + 2), ("Down", context + 3)):
        if arity(name) != size:
            raise ValueError(f"expected {size} inputs for {name}")

    def record(name: str, prefix: str, size: int) -> str:
        fields = "; ".join(f"{prefix}{i}: nat" for i in range(size))
        return f"Record {name} := {{ {fields} }}."

    cfg = " ".join(f"(cfg{i} c)" for i in range(context))
    x = " ".join(f"(field{i} x)" for i in range(width))
    y = " ".join(f"(field{i} y)" for i in range(width))
    m = gallina_module_name(checked.translation.module)
    laws = _identifier(property_module)
    return rf"""From Stdlib Require Import Bool.Bool Arith.PeanoNat Lists.List Sorting.Sorted.
Require Import {_identifier(source_unit)} {_identifier(property_unit)}.
Module {_identifier(proof_module)}.
{record("config", "cfg", context)}
{record("item", "field", width)}
Definition valid c p := {m}.f_Valid p {cfg}.
Definition ordered x y := {m}.f_Ordered {x} {y} = true.
Definition clear c p x := {m}.f_Clear p {cfg} {x}.
Definition advance c p x := {m}.f_{step} p {cfg} {x}.
Definition accept c p limit := {m}.f_Accept p {cfg} limit.
Definition scan c p xs := fold_left (advance c) xs p.

Lemma step_spec c p x : valid c p = true ->
  p <= advance c p x /\ valid c (advance c p x) = true /\ clear c (advance c p x) x = true.
Proof.
  intro V. pose proof ({laws}.Progress p {cfg} {x}) as H.
  change (negb (valid c p) || ((p <=? advance c p x) &&
    valid c (advance c p x) && clear c (advance c p x) x) = true) in H.
  rewrite V in H. cbn [negb orb] in H.
  rewrite !andb_true_iff, Nat.leb_le in H. tauto.
Qed.

Lemma least c p x q : valid c p = true -> p <= q -> valid c q = true ->
  clear c q x = true -> advance c p x <= q.
Proof.
  intros P L Q C. apply Nat.leb_le in L.
  pose proof ({laws}.Minimal p {cfg} {x} q) as H.
  change (negb (valid c p) || negb (p <=? q) || negb (valid c q) ||
          negb (clear c q x) || (advance c p x <=? q) = true) in H.
  rewrite P, L, Q, C in H. apply Nat.leb_le. exact H.
Qed.

Lemma stable c xs : forall p x, valid c p = true ->
  Forall (ordered x) xs -> clear c p x = true -> clear c (scan c p xs) x = true.
Proof.
  induction xs as [|y ys IH]; intros p x P O C; [exact C|].
  inversion O as [|? ? XY YS]; subst. unfold ordered in XY.
  apply (IH (advance c p y) x); [apply step_spec; exact P | exact YS |].
  pose proof ({laws}.Stable p {cfg} {x} {y}) as H.
  change (negb (valid c p) || negb ({m}.f_Ordered {x} {y}) ||
          negb (clear c p x) || clear c (advance c p y) x = true) in H.
  rewrite P, XY, C in H. exact H.
Qed.

Theorem scan_spec c xs : forall p, StronglySorted ordered xs -> valid c p = true ->
  p <= scan c p xs /\ valid c (scan c p xs) = true /\
  Forall (fun x => clear c (scan c p xs) x = true) xs /\
  forall q, p <= q -> valid c q = true -> Forall (fun x => clear c q x = true) xs ->
    scan c p xs <= q.
Proof.
  induction xs as [|x xs IH]; intros p S V.
  - split; [apply Nat.le_refl|]. split; [exact V|]. split; [constructor|].
    intros q L _ _. exact L.
  - inversion S as [|? ? sorted higher]; subst.
    destruct (step_spec c p x V) as (le & ok & good).
    destruct (IH _ sorted ok) as (lt & final & rest & minimal).
    split; [exact (Nat.le_trans _ _ _ le lt)|]. split; [exact final|]. split.
    + constructor; [exact (stable c xs _ _ ok higher good) | exact rest].
    + intros q L Q X. inversion X; subst. apply minimal; try assumption.
      apply least; assumption.
Qed.

Theorem fit_exists c xs limit : StronglySorted ordered xs -> valid c 0 = true ->
  (accept c (scan c 0 xs) limit = true <->
   exists q, valid c q = true /\ accept c q limit = true /\ Forall (fun x => clear c q x = true) xs).
Proof.
  intros S V. destruct (scan_spec c xs 0 S V) as (_ & ok & all & minimal).
  split.
  - intro H. exists (scan c 0 xs). tauto.
  - intros (q & Q & A & X).
    pose proof (minimal q (Nat.le_0_l q) Q X) as L. apply Nat.leb_le in L.
    pose proof ({laws}.Down (scan c 0 xs) {cfg} limit q) as H.
    change (negb (valid c (scan c 0 xs)) || negb (scan c 0 xs <=? q) ||
            negb (accept c q limit) || accept c (scan c 0 xs) limit = true) in H.
    rewrite ok, L, A in H. exact H.
Qed.
End {proof_module}.
"""
