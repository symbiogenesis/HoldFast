(* SPDX-License-Identifier: Apache-2.0 *)
(* [Indexed branch calls](../../docs/tooling/elaboration-prototype.md#checking-indexed-branches).
   A cast can occur on either side of an application. An imported operation
   has a type in the closing context. Its implementation remains opaque. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
Require Import source_typing_index source_typing source_typing_mixed source_typing_closures.
Require Import source_typing_transport.
Import StableIndex SourceTyping Mixed Closures ListNotations.

Module BranchCalls.

Inductive expression :=
| Plain (t : Mixed.expr)
| Apply (f a : expression)
| Specialize (f : expression) (x : ix)
| Convert (a : expression) (steps : list Branch.hop) (B : ty).

Fixpoint erase t :=
  match t with
  | Plain a => a
  | Apply f a => Call (erase f) (erase a)
  | Specialize f x => Supply (erase f) x
  | Convert a _ _ => erase a
  end.

Section Checking.
Context (g : Branch.equations) (env : signature) (d : nat) (G : list ty).

Inductive derives : expression -> ty -> Prop :=
| Base : forall a A, Mixed.derives env d G a A -> derives (Plain a) A
| Invoke : forall f a A B C, derives f (Arrow A B) -> derives a C ->
    same env C A -> derives (Apply f a) B
| Index : forall f x B, derives f (Pi B) -> scoped d x ->
    derives (Specialize f x) (inst B x)
| Chain : forall a steps A B, derives a A -> Branch.accepted g env d A steps B ->
    derives (Convert a steps B) B.

Fixpoint infer t : option ty :=
  match t with
  | Plain a => Mixed.infer env d G a
  | Apply f a =>
    match infer f, infer a with
    | Some (Arrow A B), Some C => if converts env C A then Some B else None
    | _, _ => None
    end
  | Specialize f x =>
    match infer f with
    | Some (Pi B) => if valid d x then Some (inst B x) else None
    | _ => None
    end
  | Convert a steps B =>
    match infer a with
    | Some A => if Branch.check g env d A steps B then Some B else None
    | _ => None
    end
  end.

Theorem exact : forall t A, infer t = Some A <-> derives t A.
Proof.
  split.
  - revert A. induction t; intros T H; cbn [infer] in H.
    + constructor. apply Mixed.exact_synthesis. assumption.
    + destruct (infer t1) as [[| | |A B| | | |]|], (infer t2) as [C|]; try discriminate.
      destruct (converts env C A) eqn:E; inversion H; subst.
      econstructor; [apply IHt1|apply IHt2|apply converts_exact]; easy.
    + destruct (infer t) as [[]|]; try discriminate.
      destruct (valid d x) eqn:E; inversion H; subst. constructor; [apply IHt|apply valid_exact]; easy.
    + destruct (infer t) as [A|]; try discriminate.
      destruct (Branch.check g env d A steps B) eqn:E; inversion H; subst.
      econstructor; [apply IHt|apply Branch.exact]; easy.
  - intro H. induction H; cbn [infer].
    + apply Mixed.exact_synthesis. assumption.
    + apply converts_exact in H1. rewrite IHderives1, IHderives2, H1. reflexivity.
    + apply valid_exact in H0. rewrite IHderives, H0. reflexivity.
    + apply Branch.exact in H0. rewrite IHderives, H0. reflexivity.
Qed.

Definition check t A :=
  Branch.scope g d && forallb (form d) G &&
  match infer t with Some B => converts env B A | None => false end.

Definition typed t A := Branch.scoped_context g d /\ Mixed.valid_context d G /\
  exists B, derives t B /\ same env B A.

Theorem checking : forall t A, check t A = true <-> typed t A.
Proof.
  intros. unfold check, typed, Mixed.valid_context.
  rewrite !andb_true_iff, Branch.scope_exact, forallb_forall, Forall_forall.
  setoid_rewrite formation_exact. setoid_rewrite <- exact.
  destruct (infer t) as [B|]; [rewrite converts_exact|].
  - split.
    + intros [[E C] S]. split; [assumption|]. split; [assumption|]. exists B. easy.
    + intros [E [C [X [H S]]]]. inversion H. easy.
  - split; [easy|]. intros [_ [_ [? [H _]]]]. discriminate.
Qed.

Fixpoint depth (t : expression) : nat :=
  match t with
  | Plain a => Mixed.depth a
  | Apply f a => S (Nat.max (depth f) (depth a))
  | Specialize f _ => S (depth f)
  | Convert a steps _ => S (length steps + depth a)
  end.

Definition decide t A fuel := if depth t <=? fuel then Some (check t A) else None.

Theorem sufficient : forall t A, exists k, forall fuel,
  (fuel < k -> decide t A fuel = None) /\
  (k <= fuel ->
    (decide t A fuel = Some true <-> typed t A) /\
    (decide t A fuel = Some false <-> ~ typed t A)).
Proof.
  intros t A. exists (depth t). intros fuel. unfold decide. rewrite <- checking.
  destruct (depth t <=? fuel) eqn:E.
  - apply Nat.leb_le in E. split; [lia|]. destruct (check t A); intuition congruence.
  - apply Nat.leb_gt in E. split; [easy|lia].
Qed.

Lemma formed_result : forall t A, derives t A -> Mixed.valid_context d G -> formed d A.
Proof.
  intros t A D. induction D; intro Ctx.
  - eapply Mixed.valid_result; eassumption.
  - exact (proj2 (IHD1 Ctx)).
  - apply inst_formed; [exact (IHD Ctx)|assumption].
  - unfold Branch.accepted in H. easy.
Qed.

(* When the first argument is a vector indexed directly by the omitted
   natural, its principal type determines the explicit argument. *)
Definition recover f a :=
  match infer f, infer a with
  | Some (Pi (Arrow (Vec (LocalVar 0)) _)), Some (Vec x) => Some (Apply (Specialize f x) a)
  | _, _ => None
  end.

Inductive omission (f a : expression) : expression -> Prop :=
| Omit : forall x B,
    derives f (Pi (Arrow (Vec (LocalVar 0)) B)) -> derives a (Vec x) ->
    omission f a (Apply (Specialize f x) a).

Theorem recovery : forall f a t, recover f a = Some t <-> omission f a t.
Proof.
  split.
  - unfold recover. destruct (infer f) as [[| |[| | |[[|[|]| |]| | | | | | |] B| | | |]| | | | |]|] eqn:F;
      try discriminate.
    destruct (infer a) as [[]|] eqn:A; inversion 1; subst. econstructor; apply exact; eassumption.
  - intro D. inversion D; subst. apply exact in H, H0. unfold recover. rewrite H, H0. reflexivity.
Qed.

Theorem recovered : forall f a t, omission f a t -> Mixed.valid_context d G ->
  exists x B, derives t (inst B x) /\ forall u, omission f a u -> u = t.
Proof.
  intros f a t D V. inversion D as [x B F A]; subst. exists x, B. split.
  - eapply Invoke; [exact (Index f x _ F (formed_result _ _ A V))|exact A|].
    apply same_exact. reflexivity.
  - intros u K. apply recovery in K, D. congruence.
Qed.

Theorem recovered_cast : forall f a t, recover f a = Some t ->
  forall steps B, check (Convert t steps B) B = true ->
  exists x C, derives t (inst C x) /\ Branch.accepted g env d (inst C x) steps B /\
              forall u, omission f a u -> u = t.
Proof.
  intros f a t H steps B K. apply recovery in H. apply checking in K.
  destruct K as [_ [V [Y [D S]]]]. inversion D; subst.
  destruct (recovered _ _ _ H V) as [x [C [T U]]].
  exists x, C. split; [assumption|]. split; [|assumption].
  match goal with
  | F : derives t ?A, W : Branch.accepted _ _ _ ?A _ _ |- _ =>
      apply exact in F, T; assert (A = inst C x) by congruence; congruence
  end.
Qed.

Section Semantics.
Context (h r : values) (vs : list value).
Context (E : Branch.holds g env h r) (V : closing env h r G vs).

Theorem fundamental : forall t A, derives t A ->
  exists v, finishes env h r vs (Run (erase t)) v /\ member env h r A v.
Proof.
  intros t A D. induction D; cbn [erase].
  - eapply Closures.fundamental; eassumption.
  - destruct IHD1 as [fn [[k T] [q [us [body [-> F]]]]]].
    destruct IHD2 as [u [[j L] U]]. apply (respects _ _ _ _ H) in U.
    destruct (F _ U) as [w [[m P] W]]. exists w. split; [|exact W].
    exists (S (k+j+m)). cbn [eval].
    rewrite (larger _ _ _ _ _ _ _ T (k+j+m) ltac:(lia)),
            (larger _ _ _ _ _ _ _ L (k+j+m) ltac:(lia)).
    eapply larger; [exact P|lia].
  - destruct IHD as [fn [[k T] [q [us [body [-> F]]]]]].
    destruct (F (interp env h r x)) as [w [[m P] W]]. exists w.
    split; [|apply instance; assumption]. exists (S (k+m)). cbn [eval].
    rewrite (larger _ _ _ _ _ _ _ T (k+m) ltac:(lia)). eapply larger; [exact P|lia].
  - destruct H as [_ [_ [_ Dp]]]. destruct IHD as [v [T M]].
    exists v. split; [|apply (Branch.erasure _ _ _ _ _ _ Dp _ _ E)]; assumption.
Qed.

Theorem total : forall t A, check t A = true ->
  exists v k, member env h r A v /\
    forall fuel, k <= fuel -> eval env h fuel r vs (Run (erase t)) = Some v.
Proof.
  intros t A C. apply checking in C. destruct C as [_ [_ [B [D S]]]].
  destruct (fundamental _ _ D) as [v [[k T] M]].
  exists v, k. split; [apply (respects _ _ _ _ S); assumption|].
  eapply larger. exact T.
Qed.

End Semantics.
End Checking.
End BranchCalls.
