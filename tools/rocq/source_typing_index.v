(* SPDX-License-Identifier: Apache-2.0 *)
(* [Explicit dependent typing](../../PLAN.md#q25ta). The entire context
   consists of immutable naturals, newest first. Every global names a natural.
   A published equation reveals its literal, None leaves the name rigid. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.

Module StableIndex.

Definition signature := nat -> option nat.

Inductive ix : Type :=
| K (n : nat)
| LocalVar (n : nat)
| Head (n : nat)
| Add (x y : ix).

Fixpoint scoped (d : nat) (x : ix) : Prop :=
  match x with
  | LocalVar n => n < d
  | Add a b => scoped d a /\ scoped d b
  | _ => True
  end.

Fixpoint valid (d : nat) (x : ix) : bool :=
  match x with
  | LocalVar n => n <? d
  | Add a b => valid d a && valid d b
  | _ => true
  end.

Lemma valid_exact : forall d x, valid d x = true <-> scoped d x.
Proof.
  intros d x. induction x; cbn; try easy.
  - apply Nat.ltb_lt.
  - rewrite andb_true_iff, IHx1, IHx2. easy.
Qed.

Section Conversion.
Context (env : signature).

Inductive step : ix -> ix -> Prop :=
| Delta : forall h n, env h = Some n -> step (Head h) (K n)
| Fold : forall n m, step (Add (K n) (K m)) (K (n + m))
| Left : forall x y z, step x y -> step (Add x z) (Add y z)
| Right : forall x y z, step x y -> step (Add z x) (Add z y).

Inductive reduces : ix -> ix -> Prop :=
| Stay : forall x, reduces x x
| More : forall x y z, step x y -> reduces y z -> reduces x z.

Definition equivalent (x y : ix) := exists z, reduces x z /\ reduces y z.

Fixpoint weight (x : ix) : nat :=
  match x with
  | Add a b => S (weight a + weight b)
  | Head _ => 1
  | _ => 0
  end.

Theorem decreasing : forall x y, step x y -> weight y < weight x.
Proof. intros x y H. induction H; cbn; lia. Qed.

Theorem terminating : forall x, Acc (fun a b => step b a) x.
Proof.
  cut (forall fuel x, weight x < fuel -> Acc (fun a b => step b a) x).
  - intros H x. apply (H (S (weight x))). lia.
  - induction fuel as [|n IH]; intros x H; [lia|].
    constructor. intros y E. apply IH. pose proof (decreasing _ _ E). lia.
Qed.

Theorem subject_reduction : forall d x y, step x y -> scoped d x -> scoped d y.
Proof. intros d x y H. induction H; cbn; intuition. Qed.

Definition plus (x y : ix) :=
  match x, y with K n, K m => K (n + m) | _, _ => Add x y end.

Fixpoint norm (x : ix) : ix :=
  match x with
  | Head h => match env h with Some n => K n | None => x end
  | Add a b => plus (norm a) (norm b)
  | _ => x
  end.

Lemma steps_l : forall x y z, reduces x y -> reduces (Add x z) (Add y z).
Proof.
  intros x y z H. induction H; [constructor|].
  eapply More; [apply Left; eassumption | assumption].
Qed.

Lemma steps_r : forall x y z, reduces x y -> reduces (Add z x) (Add z y).
Proof.
  intros x y z H. induction H; [constructor|].
  eapply More; [apply Right; eassumption | assumption].
Qed.

Lemma chain : forall x y z, reduces x y -> reduces y z -> reduces x z.
Proof.
  intros x y z H. induction H; intro T; [assumption|].
  eapply More; [eassumption | apply IHreduces; assumption].
Qed.

Theorem reaches : forall x, reduces x (norm x).
Proof.
  induction x; cbn; try apply Stay.
  - destruct (env n) eqn:E; [eapply More; [apply Delta; exact E | constructor] | constructor].
  - eapply chain; [apply steps_l; exact IHx1 |].
    eapply chain; [apply steps_r; exact IHx2 |].
    destruct (norm x1), (norm x2); try apply Stay.
    eapply More; [apply Fold|constructor].
Qed.

Lemma stable : forall x y, step x y -> norm x = norm y.
Proof.
  intros x y H. induction H; cbn; [rewrite H | | rewrite IHstep | rewrite IHstep]; reflexivity.
Qed.

Lemma stable_steps : forall x y, reduces x y -> norm x = norm y.
Proof.
  intros x y H. induction H; [reflexivity|].
  rewrite (stable _ _ H). assumption.
Qed.

Theorem conversion_exact : forall x y, equivalent x y <-> norm x = norm y.
Proof.
  split.
  - intros [z [A B]]. rewrite (stable_steps _ _ A), (stable_steps _ _ B). reflexivity.
  - intro H. exists (norm y). split; [rewrite <- H |]; apply reaches.
Qed.

Definition normal (x : ix) := forall y, ~ step x y.

Lemma normal_add : forall a b, normal a -> normal b -> normal (plus a b).
Proof.
  intros a b Ha Hb y S. destruct a, b; cbn in S; inversion S; subst;
    first [eapply Ha; eassumption | eapply Hb; eassumption].
Qed.

Theorem normalizes : forall x, normal (norm x).
Proof.
  induction x; cbn.
  - intros y H. inversion H.
  - intros y H. inversion H.
  - destruct (env n) eqn:E; intros y H; inversion H; congruence.
  - apply normal_add; assumption.
Qed.

Theorem unique : forall x y, reduces x y -> normal y -> y = norm x.
Proof.
  intros x y H N. rewrite (stable_steps _ _ H).
  assert (Q : forall a b, normal a -> reduces a b -> a = b).
  { intros a b T R. destruct R; [reflexivity|]. exfalso. eapply T. eassumption. }
  apply Q; [assumption|apply reaches].
Qed.

Fixpoint transparent (x : ix) : Prop :=
  match x with
  | Head h => exists n, env h = Some n
  | Add a b => transparent a /\ transparent b
  | _ => True
  end.

Theorem canonical : forall x, scoped 0 x -> transparent x -> exists n, norm x = K n.
Proof.
  induction x; cbn; intros C T.
  - eexists. reflexivity.
  - lia.
  - destruct T as [v E]. rewrite E. eexists. reflexivity.
  - destruct C as [C D], T as [T U].
    destruct (IHx1 C T) as [u A], (IHx2 D U) as [v B].
    rewrite A, B. eexists. reflexivity.
Qed.

Fixpoint run (fuel : nat) (x : ix) : option ix :=
  match fuel with
  | 0 => None
  | S n =>
    match x with
    | Add a b =>
      match run n a, run n b with
      | Some u, Some v => Some (plus u v)
      | _, _ => None
      end
    | _ => Some (norm x)
    end
  end.

Fixpoint height (x : ix) : nat :=
  match x with Add a b => S (Nat.max (height a) (height b)) | _ => 1 end.

Theorem run_exact : forall fuel x,
  run fuel x = if height x <=? fuel then Some (norm x) else None.
Proof.
  induction fuel as [|n IH]; intros x; destruct x; cbn; try reflexivity.
  rewrite IH, IH.
  destruct (height x1 <=? n) eqn:A, (height x2 <=? n) eqn:B,
    (Nat.max (height x1) (height x2) <=? n) eqn:C; try reflexivity;
    repeat match goal with
    | H : (_ <=? _) = true |- _ => apply Nat.leb_le in H
    | H : (_ <=? _) = false |- _ => apply Nat.leb_gt in H
    end; lia.
Qed.

End Conversion.

Definition ix_dec (x y : ix) : {x = y} + {x <> y}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Definition conv (env : signature) (x y : ix) : bool :=
  if ix_dec (norm env x) (norm env y) then true else false.

Theorem conv_exact : forall env x y, conv env x y = true <-> equivalent env x y.
Proof.
  intros. unfold conv. rewrite conversion_exact.
  destruct (ix_dec (norm env x) (norm env y)); intuition discriminate.
Qed.

Definition values := nat -> nat.
Definition push (n : nat) (rho : values) : values :=
  fun i => match i with 0 => n | S k => rho k end.

Fixpoint interp (env : signature) (hidden rho : values) (x : ix) : nat :=
  match x with
  | K n => n
  | LocalVar i => rho i
  | Head h => match env h with Some a => a | None => hidden h end
  | Add a b => interp env hidden rho a + interp env hidden rho b
  end.

Lemma step_sound : forall env h rho x y, step env x y ->
  interp env h rho x = interp env h rho y.
Proof.
  intros env h rho x y H. induction H; cbn; [rewrite H | | rewrite IHstep | rewrite IHstep]; reflexivity.
Qed.

Lemma reduces_sound : forall env h rho x y, reduces env x y ->
  interp env h rho x = interp env h rho y.
Proof.
  intros env h rho x y H. induction H; [reflexivity|].
  rewrite (step_sound _ h rho _ _ H). assumption.
Qed.

Theorem conversion_sound : forall env h rho x y, equivalent env x y ->
  interp env h rho x = interp env h rho y.
Proof.
  intros env h rho x y [z [A B]].
  rewrite (reduces_sound _ h rho _ _ A), (reduces_sound _ h rho _ _ B). reflexivity.
Qed.

End StableIndex.
