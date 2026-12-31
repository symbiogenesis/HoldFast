(* SPDX-License-Identifier: Apache-2.0 *)
(* Local evidence for [indexed matches](../../docs/tooling/elaboration-prototype.md#values-and-control-flow).
   A constructor supplies equalities in its branch. Each transport selects a
   scoped proof and a type family with one extra natural binder. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
Require Import source_typing_index source_typing source_typing_mixed source_typing_closures.
Import StableIndex SourceTyping ListNotations.

Module Branch.

Definition equations := list (ix * ix).
Inductive proof := Use (slot : nat) | Flip (p : proof) | Peel (p : proof).

Inductive predecessor : ix -> ix -> Prop :=
| Positive : forall n, predecessor (K (S n)) (K n)
| Successor : forall x, predecessor (succ x) x.

Definition lower (x : ix) :=
  match x with K (S n) => Some (K n) | Add (K 1) a => Some a | _ => None end.

Lemma lower_exact : forall x y, lower x = Some y <-> predecessor x y.
Proof.
  split.
  - destruct x as [[|n]| | |a b]; cbn; try discriminate.
    + intros H. inversion H; constructor.
    + destruct a as [[|[|]]| | |]; try discriminate. intros H. inversion H; constructor.
  - intro H. inversion H; reflexivity.
Qed.

Section Contextual.
Context (g : equations).

Inductive proves : proof -> ix -> ix -> Prop :=
| Hyp : forall i x y, nth_error g i = Some (x, y) -> proves (Use i) x y
| Symmetric : forall p x y, proves p x y -> proves (Flip p) y x
| Inject : forall p a b x y, proves p a b ->
    predecessor a x -> predecessor b y -> proves (Peel p) x y.

Fixpoint infer (p : proof) : option (ix * ix) :=
  match p with
  | Use i => nth_error g i
  | Flip q => match infer q with Some (a,b) => Some (b,a) | _ => None end
  | Peel q =>
    match infer q with
    | Some (a,b) =>
      match lower a, lower b with Some x, Some y => Some (x,y) | _, _ => None end
    | None => None
    end
  end.

Theorem proof_exact : forall p x y, infer p = Some (x,y) <-> proves p x y.
Proof.
  split.
  - revert x y. induction p; cbn; intros x y E.
    + constructor. exact E.
    + destruct (infer p) as [[a b]|] eqn:F; try discriminate.
      inversion E; subst. constructor. apply IHp. reflexivity.
    + destruct (infer p) as [[a b]|] eqn:F; try discriminate.
      destruct (lower a) eqn:A, (lower b) eqn:B; try discriminate.
      inversion E; subst. eapply Inject; [apply IHp; reflexivity|apply lower_exact|apply lower_exact]; eassumption.
  - intro D. induction D; cbn; [assumption|rewrite IHD; reflexivity|].
    apply lower_exact in H, H0. rewrite IHD, H, H0. reflexivity.
Qed.

Definition confirms (p : proof) (x y : ix) :=
  match infer p with
  | Some (a,b) => if ix_dec x a then if ix_dec y b then true else false else false
  | None => false
  end.

Lemma confirmed : forall p x y, confirms p x y = true <-> proves p x y.
Proof.
  intros. unfold confirms. rewrite <- proof_exact.
  destruct (infer p) as [[a b]|]; [destruct (ix_dec x a), (ix_dec y b)|]; split; congruence.
Qed.

Context (env : signature).
Definition scoped_context d := Forall (fun xy => scoped d (fst xy) /\ scoped d (snd xy)) g.
Definition scope d := forallb (fun xy => valid d (fst xy) && valid d (snd xy)) g.

Lemma scope_exact : forall d, scope d = true <-> scoped_context d.
Proof.
  intros. unfold scope, scoped_context. rewrite forallb_forall, Forall_forall.
  setoid_rewrite andb_true_iff. setoid_rewrite valid_exact. easy.
Qed.

Definition holds h r := Forall (fun xy => interp env h r (fst xy) = interp env h r (snd xy)) g.

Lemma peel_sound : forall x y, predecessor x y ->
  forall h r, interp env h r x = S (interp env h r y).
Proof. intros x y P. inversion P; reflexivity. Qed.

Theorem consequence : forall p x y, proves p x y ->
  forall h r, holds h r -> interp env h r x = interp env h r y.
Proof.
  intros p x y D. induction D; intros h r E.
  - unfold holds in E. rewrite Forall_forall in E. apply (E (x,y)). eapply nth_error_In. exact H.
  - symmetry. auto.
  - specialize (IHD h r E). rewrite (peel_sound _ _ H), (peel_sound _ _ H0) in IHD.
    injection IHD. easy.
Qed.

(* The grammar checks supplied paths. Failure does not exclude a different
   family or a different equality proof. *)
Inductive hop := Cast (p : proof) (x y : ix) (family : ty).

Context (d : nat).
Inductive path : ty -> list hop -> ty -> Prop :=
| Finish : forall A B, same env A B -> path A [] B
| Change : forall A B p x y F tail,
    proves p x y -> formed (S d) F ->
    same env A (inst F x) -> path (inst F y) tail B ->
    path A (Cast p x y F :: tail) B.

Fixpoint follow (A : ty) (steps : list hop) (B : ty) : bool :=
  match steps with
  | [] => converts env A B
  | Cast p x y F :: tail =>
    confirms p x y && form (S d) F && converts env A (inst F x) &&
    follow (inst F y) tail B
  end.

Lemma follows : forall steps A B, follow A steps B = true <-> path A steps B.
Proof.
  induction steps as [|[p x y F] tail IH]; intros; cbn [follow].
  - rewrite converts_exact. split; [constructor|intro D; inversion D]; assumption.
  - rewrite !andb_true_iff, confirmed, formation_exact, converts_exact, IH.
    split; [intros [[[P C] E] D]; constructor|intro D; inversion D; subst]; easy.
Qed.

Definition accepted A steps B :=
  scoped_context d /\ formed d A /\ formed d B /\ path A steps B.

Definition check A steps B :=
  scope d && form d A && form d B && follow A steps B.

Theorem exact : forall A steps B, check A steps B = true <-> accepted A steps B.
Proof.
  intros. unfold check, accepted. rewrite !andb_true_iff, scope_exact, !formation_exact, follows.
  intuition.
Qed.

Definition bounded A (steps : list hop) B fuel :=
  if length steps <=? fuel then Some (check A steps B) else None.

Theorem decision : forall A steps B fuel, length steps <= fuel ->
   (bounded A steps B fuel = Some true <-> accepted A steps B) /\
   (bounded A steps B fuel = Some false <-> ~ accepted A steps B).
Proof.
  intros A steps B fuel H. apply Nat.leb_le in H. unfold bounded. rewrite H, <- exact.
  destruct (check A steps B); intuition congruence.
Qed.

Theorem erasure : forall A steps B, path A steps B -> forall h r, holds h r ->
  forall v, Closures.member env h r A v <-> Closures.member env h r B v.
Proof.
  intros A steps B D. induction D; intros h r E v.
  - apply Closures.respects. assumption.
  - rewrite (Closures.respects _ h _ _ H1), <- (IHD _ _ E), !Closures.instance.
    rewrite (consequence _ _ _ H h r E). easy.
Qed.

Theorem evaluation : forall G t A steps B, Mixed.check env d G t A = true ->
  check A steps B = true -> forall h r vs, holds h r -> Closures.closing env h r G vs ->
  exists v k, Closures.member env h r B v /\
    forall fuel, k <= fuel -> Closures.eval env h fuel r vs (Closures.Run t) = Some v.
Proof.
  intros G t A steps B M C h r vs E V. apply exact in C. destruct C as [_ [_ [_ D]]].
  destruct (Closures.total env h d G t A M r vs V) as [v [k [L T]]].
  exists v, k. split; [apply (erasure _ _ _ D h r E v)|]; assumption.
Qed.

Theorem extent : forall x steps y, check (Vec x) steps (Vec y) = true ->
  forall h r, holds h r -> interp env h r x = interp env h r y.
Proof.
  intros x steps y C h r E. apply exact in C. destruct C as [_ [_ [_ D]]].
  pose proof (proj1 (erasure _ _ _ D h r E (Closures.Data (interp env h r x))) eq_refl) as H.
  cbn [Closures.member] in H. congruence.
Qed.

(* The index changes, never the observed payload, for any vector representation. *)
Theorem contents : forall x steps y (C : check (Vec x) steps (Vec y) = true)
  h r (E : holds h r) (V : nat -> Type) (A : Type) (observe : forall n, V n -> A)
  (v : V (interp env h r x)),
  observe _ (eq_rect _ V v _ (extent x steps y C h r E)) = observe _ v.
Proof.
  intros. generalize (extent x steps y C h r E). generalize (interp env h r y).
  intros n H. destruct H. reflexivity.
Qed.

Definition apart (x y : ix) :=
  match x, y with
  | K n, K m => negb (n =? m)
  | K 0, Add (K 1) _ | Add (K 1) _, K 0 => true
  | _, _ => false
  end.

Lemma apart_sound : forall x y, apart x y = true ->
  forall h r, interp env h r x <> interp env h r y.
Proof.
  intros x y H h r.
  destruct x as [[|n]| | |[[|[|]]| | |] b], y as [[|m]| | |[[|[|]]| | |] e];
    try discriminate.
  change (negb (S n =? S m) = true) in H.
  apply negb_true_iff, Nat.eqb_neq in H. exact H.
Qed.

Definition excludes p x y := scope d && confirms p x y && apart x y.

Theorem impossible : forall p x y, excludes p x y = true ->
  forall h r, ~ holds h r.
Proof.
  intros p x y H h r E. unfold excludes in H. rewrite !andb_true_iff, confirmed in H.
  destruct H as [[_ D] N]. exact (apart_sound _ _ N h r (consequence _ _ _ D h r E)).
Qed.

End Contextual.
End Branch.
