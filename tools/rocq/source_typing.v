(* SPDX-License-Identifier: Apache-2.0 *)
(* [Pure dependent functions](../../docs/tooling/elaboration-prototype.md#types-calls-and-proofs).
   Each Pi binds one stable natural. Vec contains unit elements, and Eq
   relates natural indices. Explicit transport consumes evidence of Eq.
   Widths distinguish byte and 16-bit values. Universe tags are exact. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
Require Import source_typing_index.
Import StableIndex.

Module SourceTyping.

Inductive width := Byte | Short.
Inductive ty :=
| Vec (size : ix)
| Eq (a b : ix)
| Pi (body : ty)
| Arrow (domain body : ty)
| Sigma (body : ty)
| Sort (level : nat)
| Word (w : width)
| Void.

Fixpoint formed (d : nat) (A : ty) : Prop :=
  match A with
  | Vec x => scoped d x
  | Eq x y => scoped d x /\ scoped d y
  | Pi B | Sigma B => formed (S d) B
  | Arrow A B => formed d A /\ formed d B
  | Sort u => u <= 8
  | _ => True
  end.

Fixpoint form (d : nat) (A : ty) : bool :=
  match A with
  | Vec x => valid d x
  | Eq x y => valid d x && valid d y
  | Pi B | Sigma B => form (S d) B
  | Arrow A B => form d A && form d B
  | Sort u => u <=? 8
  | _ => true
  end.

Theorem formation_exact : forall A d, form d A = true <-> formed d A.
Proof.
  induction A; intros d; cbn.
  - apply valid_exact.
  - rewrite andb_true_iff, !valid_exact. easy.
  - apply IHA.
  - rewrite andb_true_iff, IHA1, IHA2. easy.
  - apply IHA.
  - apply Nat.leb_le.
  - easy.
  - easy.
Qed.

Inductive same (env : signature) : ty -> ty -> Prop :=
| SameVec : forall x y, equivalent env x y -> same env (Vec x) (Vec y)
| SameEq : forall a b x y, equivalent env a x -> equivalent env b y ->
    same env (Eq a b) (Eq x y)
| SamePi : forall a b, same env a b -> same env (Pi a) (Pi b)
| SameArrow : forall a b x y, same env a x -> same env b y ->
    same env (Arrow a b) (Arrow x y)
| SameSigma : forall a b, same env a b -> same env (Sigma a) (Sigma b)
| SameSort : forall u, same env (Sort u) (Sort u)
| SameWord : forall w, same env (Word w) (Word w)
| SameVoid : same env Void Void.

Fixpoint normalize (env : signature) (A : ty) : ty :=
  match A with
  | Vec x => Vec (norm env x)
  | Eq x y => Eq (norm env x) (norm env y)
  | Pi B => Pi (normalize env B)
  | Arrow A B => Arrow (normalize env A) (normalize env B)
  | Sigma B => Sigma (normalize env B)
  | _ => A
  end.

Theorem same_exact : forall env A B, same env A B <-> normalize env A = normalize env B.
Proof.
  intros env A B. split.
  - intro H. induction H; cbn; repeat match goal with
    | E : equivalent _ _ _ |- _ => apply conversion_exact in E
    end; congruence.
  - revert B. induction A; destruct B; cbn; intros H; inversion H; subst;
      constructor; first [apply conversion_exact; assumption | auto].
Qed.

Definition ty_dec (a b : ty) : {a = b} + {a <> b}.
Proof. decide equality; first [apply Nat.eq_dec | apply ix_dec | decide equality]. Defined.

Definition converts (env : signature) (A B : ty) :=
  if ty_dec (normalize env A) (normalize env B) then true else false.

Theorem converts_exact : forall env A B, converts env A B = true <-> same env A B.
Proof.
  intros. unfold converts. rewrite same_exact.
  destruct (ty_dec (normalize env A) (normalize env B)); intuition discriminate.
Qed.

Theorem inversion_pi : forall env A B,
  same env (Pi A) B <-> exists C, B = Pi C /\ same env A C.
Proof.
  split; [intro H; inversion H; subst; eexists; split; [reflexivity|assumption]|].
  intros [? [-> H]]. constructor. assumption.
Qed.

Fixpoint replace (s : nat -> ix) (x : ix) : ix :=
  match x with
  | LocalVar n => s n
  | Add a b => Add (replace s a) (replace s b)
  | _ => x
  end.

Definition up (s : nat -> ix) : nat -> ix :=
  fun k => match k with 0 => LocalVar 0 | S i => replace (fun j => LocalVar (S j)) (s i) end.

Fixpoint subst (s : nat -> ix) (A : ty) : ty :=
  match A with
  | Vec x => Vec (replace s x)
  | Eq x y => Eq (replace s x) (replace s y)
  | Pi B => Pi (subst (up s) B)
  | Arrow A B => Arrow (subst s A) (subst s B)
  | Sigma B => Sigma (subst (up s) B)
  | _ => A
  end.

Definition inst (B : ty) (x : ix) :=
  subst (fun i => match i with 0 => x | S n => LocalVar n end) B.

Lemma replace_scoped : forall x d e s, scoped d x ->
  (forall i, i < d -> scoped e (s i)) -> scoped e (replace s x).
Proof. induction x; cbn; intros; intuition eauto. Qed.

Theorem substitution : forall A d e s, formed d A ->
  (forall i, i < d -> scoped e (s i)) -> formed e (subst s A).
Proof.
  induction A; cbn; intros d e s H K; try assumption.
  - eapply replace_scoped; eassumption.
  - destruct H. split; eapply replace_scoped; eassumption.
  - eapply IHA; [exact H |]. intros [|i] L; cbn; [lia|].
    apply (replace_scoped _ e); [apply K; lia|]. cbn. intros. lia.
  - destruct H. split; [eapply IHA1|eapply IHA2]; eassumption.
  - eapply IHA; [exact H |]. intros [|i] L; cbn; [lia|].
    apply (replace_scoped _ e); [apply K; lia|]. cbn. intros. lia.
Qed.

Lemma inst_formed : forall B d x,
  formed (S d) B -> scoped d x -> formed d (inst B x).
Proof.
  intros B d x H C. unfold inst. eapply substitution; [exact H|].
  intros [|i] L; cbn; [assumption|lia].
Qed.

(* Match exposes a predecessor in its successor branch. The motive is
   Vec<Unit,n>. Add x 0 stays neutral when x is neutral, so RightZero
   really needs transport. The proof is interpreted by Nat.add_0_r. *)
Definition succ (x : ix) := Add (K 1) x.
Inductive term : Type :=
| Make (x : ix)
| Reflexive (x : ix)
| RightZero (x : ix)
| Transport (evidence data : term)
| Lambda (body : term)
| Apply (fn : term) (arg : ix)
| Match (arg : ix) (at_zero at_succ : term)
| Universe (u : nat)
| Lit (w : width) (n : nat)
| Impossible (evidence : term).

Definition fits (w : width) (n : nat) :=
  n <? 2 ^ (match w with Byte => 8 | Short => 16 end).

Section Typing.
Context (env : signature).

Inductive derives : nat -> term -> ty -> Prop :=
| DMake : forall d x, scoped d x -> derives d (Make x) (Vec x)
| DRefl : forall d x, scoped d x -> derives d (Reflexive x) (Eq x x)
| DZero : forall d x, scoped d x -> derives d (RightZero x) (Eq (Add x (K 0)) x)
| DCast : forall d p v x y z,
    derives d p (Eq x y) -> derives d v (Vec z) -> equivalent env z x ->
    derives d (Transport p v) (Vec y)
| DLambda : forall d body B, derives (S d) body B -> derives d (Lambda body) (Pi B)
| DApply : forall d f a B, derives d f (Pi B) -> scoped d a -> derives d (Apply f a) (inst B a)
| DMatch : forall d a l r x y, scoped d a ->
    derives d l (Vec x) -> equivalent env x (K 0) ->
    derives (S d) r (Vec y) -> equivalent env y (succ (LocalVar 0)) ->
    derives d (Match a l r) (Vec a)
| DUniverse : forall d u, u < 8 -> derives d (Universe u) (Sort (S u))
| DLit : forall d w n, n < 2 ^ (match w with Byte => 8 | Short => 16 end) ->
    derives d (Lit w n) (Word w)
| DImpossible : forall d p x y n, derives d p (Eq x y) ->
    equivalent env x (K 0) -> equivalent env y (K (S n)) -> derives d (Impossible p) Void.

Definition typed d t B := exists A, derives d t A /\ same env A B.

Fixpoint infer (d : nat) (t : term) : option ty :=
  match t with
  | Make x => if valid d x then Some (Vec x) else None
  | Reflexive x => if valid d x then Some (Eq x x) else None
  | RightZero x => if valid d x then Some (Eq (Add x (K 0)) x) else None
  | Transport p v =>
    match infer d p, infer d v with
    | Some (Eq x y), Some (Vec z) => if conv env z x then Some (Vec y) else None
    | _, _ => None
    end
  | Lambda body =>
    match infer (S d) body with Some B => Some (Pi B) | None => None end
  | Apply f a =>
    match infer d f with
    | Some (Pi B) => if valid d a then Some (inst B a) else None
    | _ => None
    end
  | Match a l r =>
    match infer d l, infer (S d) r with
    | Some (Vec x), Some (Vec y) =>
      if valid d a && conv env x (K 0) && conv env y (succ (LocalVar 0))
      then Some (Vec a) else None
    | _, _ => None
    end
  | Universe u => if u <? 8 then Some (Sort (S u)) else None
  | Lit w n => if fits w n then Some (Word w) else None
  | Impossible p =>
    match infer d p with
    | Some (Eq x y) =>
      match norm env y with
      | K (S _) => if conv env x (K 0) then Some Void else None
      | _ => None
      end
    | _ => None
    end
  end.

Lemma infer_complete : forall d t A, derives d t A -> infer d t = Some A.
Proof.
  intros d t A H. induction H; cbn [infer]; unfold fits;
    repeat match goal with
    | E : infer _ _ = Some _ |- _ => rewrite E
    | E : scoped _ _ |- _ => apply valid_exact in E; rewrite E
    | E : equivalent env ?x ?y |- context [conv env ?x ?y] =>
        apply conv_exact in E; rewrite E
    | E : ?a < ?b |- context [Nat.ltb ?a ?b] => apply Nat.ltb_lt in E; rewrite E
    end; try reflexivity.
  apply conversion_exact in H1. rewrite H1. reflexivity.
Qed.

Lemma infer_sound : forall t d A, infer d t = Some A -> derives d t A.
Proof.
  induction t; intros d A E; cbn [infer] in E;
    repeat match type of E with
    | context [infer ?d ?t] => destruct (infer d t) as [[| | | | | | |]|] eqn:?; try discriminate
    | context [if ?b then _ else _] => destruct b eqn:?; try discriminate
    | context [match norm env ?x with _ => _ end] =>
        destruct (norm env x) as [[|]| | |] eqn:?; try discriminate
    end; inversion E; subst; clear E;
    repeat match goal with
    | H : _ && _ = true |- _ => apply andb_true_iff in H; destruct H
    | H : valid _ _ = true |- _ => apply valid_exact in H
    | H : conv _ _ _ = true |- _ => apply conv_exact in H
    | H : fits _ _ = true |- _ => unfold fits in H
    | H : (_ <? _) = true |- _ => apply Nat.ltb_lt in H
    end; first [eapply DImpossible | econstructor]; eauto using conversion_exact.
  apply conversion_exact. cbn. eassumption.
Qed.

Theorem synth_exact : forall d t A, infer d t = Some A <-> derives d t A.
Proof. split; [apply infer_sound | apply infer_complete]. Qed.

Theorem synthesis_unique : forall d t A B, derives d t A -> derives d t B -> A = B.
Proof.
  intros d t A B H K. apply infer_complete in H. apply infer_complete in K. congruence.
Qed.

Theorem derivation_formed : forall d t A, derives d t A -> formed d A.
Proof.
  intros d t A H. induction H; cbn in *; try easy.
  apply inst_formed; assumption.
Qed.

Definition check d t B :=
  match infer d t with Some A => converts env A B | None => false end.

Theorem checker_exact : forall d t B, check d t B = true <-> typed d t B.
Proof.
  intros d t B. unfold check, typed. split.
  - destruct (infer d t) eqn:E; [|discriminate]. intro K.
    eexists. split; [apply infer_sound; exact E | apply converts_exact; exact K].
  - intros [A [H K]]. rewrite (infer_complete _ _ _ H). apply converts_exact. assumption.
Qed.

Theorem coherent : forall d t A B, typed d t A -> typed d t B -> same env A B.
Proof.
  intros d t A B [X [H S]] [Y [J T]].
  rewrite (synthesis_unique _ _ _ _ H J) in S.
  apply same_exact in S. apply same_exact in T. apply same_exact. congruence.
Qed.

End Typing.

(* Pointwise interpretation in the locked foundation. Opaque heads can
   denote any natural. Each vector is a sequence of exactly its index length. *)
Section Meaning.
Context (env : signature) (h : values).

Fixpoint realizes (rho : values) (A : ty) : Prop :=
  match A with
  | Vec x => exists xs : list unit, length xs = interp env h rho x
  | Eq x y => interp env h rho x = interp env h rho y
  | Pi B => forall n, realizes (push n rho) B
  | Arrow A B => realizes rho A -> realizes rho B
  | Sigma B => exists n, realizes (push n rho) B
  | Word w => exists n, n < 2 ^ (match w with Byte => 8 | Short => 16 end)
  | Sort u => u <= 8
  | Void => False
  end.

Lemma replace_interp : forall x s rho rho',
  (forall i, interp env h rho (s i) = rho' i) ->
  interp env h rho (replace s x) = interp env h rho' x.
Proof.
  induction x; cbn; intros s rho rho' E; try reflexivity; [apply E|].
  rewrite (IHx1 _ _ _ E), (IHx2 _ _ _ E). reflexivity.
Qed.

Theorem substitution_sound : forall A s rho rho',
  (forall i, interp env h rho (s i) = rho' i) ->
  (realizes rho (subst s A) <-> realizes rho' A).
Proof.
  induction A; cbn; intros s rho rho' E; try easy.
  - rewrite (replace_interp _ _ _ _ E). easy.
  - rewrite !(replace_interp _ _ _ _ E). easy.
  - assert (P : forall n, realizes (push n rho) (subst (up s) A) <->
                          realizes (push n rho') A).
    { intro n. apply IHA. intros [|i]; cbn; [reflexivity |].
      rewrite <- E. apply replace_interp. reflexivity. }
    split; intros F n; apply P; apply F.
  - rewrite (IHA1 _ _ _ E), (IHA2 _ _ _ E). easy.
  - assert (P : forall n, realizes (push n rho) (subst (up s) A) <->
                          realizes (push n rho') A).
    { intro n. apply IHA. intros [|i]; cbn; [reflexivity |].
      rewrite <- E. apply replace_interp. reflexivity. }
    split; intros [n H]; exists n; apply P; assumption.
Qed.

Lemma instantiate : forall A x rho,
  realizes rho (inst A x) <-> realizes (push (interp env h rho x) rho) A.
Proof. intros. apply substitution_sound. intros [|i]; reflexivity. Qed.

Lemma same_realization : forall A B, same env A B -> forall rho, realizes rho A <-> realizes rho B.
Proof.
  intros A B H. induction H; intros rho; cbn in *; try easy.
  - rewrite <- (conversion_sound _ h rho _ _ H). easy.
  - rewrite <- (conversion_sound _ h rho _ _ H), <- (conversion_sound _ h rho _ _ H0). easy.
  - split; intros R n; apply IHsame, R.
  - rewrite IHsame1, IHsame2. easy.
  - split; intros [n X]; exists n; apply IHsame, X.
Qed.

Lemma same_sound : forall A B, same env A B -> forall rho, realizes rho A -> realizes rho B.
Proof. intros A B H rho. apply (proj1 (same_realization _ _ H rho)). Qed.

Theorem sound : forall d t A, derives env d t A -> forall rho, realizes rho A.
Proof.
  intros d t A H. induction H; intros rho; cbn [realizes] in *.
  - exists (repeat tt (interp env h rho x)). apply repeat_length.
  - reflexivity.
  - cbn. apply Nat.add_0_r.
  - rewrite <- (IHderives1 rho), <- (conversion_sound _ h rho _ _ H1). apply IHderives2.
  - intro n. apply IHderives.
  - apply instantiate. apply IHderives.
  - destruct (interp env h rho a) eqn:E.
    + pose proof (IHderives1 rho) as V.
      rewrite (conversion_sound _ h rho _ _ H1) in V. exact V.
    + pose proof (IHderives2 (push n rho)) as V.
      rewrite (conversion_sound _ h _ _ _ H3) in V. exact V.
  - exact H.
  - exists n. exact H.
  - specialize (IHderives rho).
    rewrite (conversion_sound _ h rho _ _ H0), (conversion_sound _ h rho _ _ H1) in IHderives.
    discriminate.
Qed.

Theorem checked_sound : forall d t A, check env d t A = true -> forall rho, realizes rho A.
Proof.
  intros d t A C rho. apply checker_exact in C. destruct C as [B [H K]].
  eapply same_sound; [exact K|]. eapply sound. exact H.
Qed.
End Meaning.

Theorem consistent : forall env t, ~ typed env 0 t Void.
Proof.
  intros env t H. apply checker_exact in H.
  exact (checked_sound env (fun _ => 0) _ _ _ H (fun _ => 0)).
Qed.

(* A decision has a structural traversal budget and a recursive reduction
   budget for the final conversion. They measure depth, not machine cycles. *)
Fixpoint reduction_depth (A : ty) : nat :=
  match A with
  | Vec x => height x
  | Eq x y => Nat.max (height x) (height y)
  | Pi B | Sigma B => reduction_depth B
  | Arrow A B => Nat.max (reduction_depth A) (reduction_depth B)
  | _ => 0
  end.

Fixpoint reduce_at (env : signature) (fuel : nat) (A : ty) : option ty :=
  match A with
  | Vec x => option_map Vec (run env fuel x)
  | Eq x y =>
    match run env fuel x, run env fuel y with
    | Some a, Some b => Some (Eq a b)
    | _, _ => None
    end
  | Pi B => option_map Pi (reduce_at env fuel B)
  | Arrow A B =>
    match reduce_at env fuel A, reduce_at env fuel B with
    | Some x, Some y => Some (Arrow x y)
    | _, _ => None
    end
  | Sigma B => option_map Sigma (reduce_at env fuel B)
  | _ => Some A
  end.

Lemma reduce_exact : forall env fuel A, reduce_at env fuel A =
  if reduction_depth A <=? fuel then Some (normalize env A) else None.
Proof.
  intros env fuel A. induction A; cbn; try reflexivity.
  - rewrite run_exact. destruct (height size <=? fuel); reflexivity.
  - rewrite !run_exact.
    destruct (height a <=? fuel) eqn:X, (height b <=? fuel) eqn:Y,
      (Nat.max (height a) (height b) <=? fuel) eqn:Z; try reflexivity;
      repeat match goal with
      | H : (_ <=? _) = true |- _ => apply Nat.leb_le in H
      | H : (_ <=? _) = false |- _ => apply Nat.leb_gt in H
      end; lia.
  - rewrite IHA. destruct (reduction_depth A <=? fuel); reflexivity.
  - rewrite IHA1, IHA2.
    destruct (reduction_depth A1 <=? fuel) eqn:X, (reduction_depth A2 <=? fuel) eqn:Y,
      (Nat.max (reduction_depth A1) (reduction_depth A2) <=? fuel) eqn:Z; try reflexivity;
      repeat match goal with
      | H : (_ <=? _) = true |- _ => apply Nat.leb_le in H
      | H : (_ <=? _) = false |- _ => apply Nat.leb_gt in H
      end; lia.
  - rewrite IHA. destruct (reduction_depth A <=? fuel); reflexivity.
Qed.

Fixpoint traversal (t : term) : nat :=
  match t with
  | Transport l r | Match _ l r => S (Nat.max (traversal l) (traversal r))
  | Apply b _ | Lambda b | Impossible b => S (traversal b)
  | _ => 1
  end.

Definition needed env d t B :=
  let depth := match infer env d t with
               | Some A => Nat.max (reduction_depth A) (reduction_depth B)
               | None => 0
               end in
  Nat.max (traversal t) depth.

Definition bounded env d t B fuel : option bool :=
  if traversal t <=? fuel then
    match infer env d t with
    | None => Some false
    | Some A =>
      match reduce_at env fuel A, reduce_at env fuel B with
      | Some x, Some y => Some (if ty_dec x y then true else false)
      | _, _ => None
      end
    end
  else None.

Lemma max_budget : forall a b n, (Nat.max a b <=? n) = ((a <=? n) && (b <=? n)).
Proof.
  intros. apply Bool.eq_true_iff_eq. rewrite andb_true_iff, !Nat.leb_le. lia.
Qed.

Theorem budget_exact : forall env d t B fuel, bounded env d t B fuel =
  if needed env d t B <=? fuel then Some (check env d t B) else None.
Proof.
  intros. unfold bounded, needed, check. rewrite max_budget.
  destruct (traversal t <=? fuel); [|reflexivity].
  destruct (infer env d t) as [A|]; [|reflexivity].
  rewrite !reduce_exact, max_budget.
  destruct (reduction_depth A <=? fuel), (reduction_depth B <=? fuel); reflexivity.
Qed.

Theorem definitive : forall env d t B fuel answer,
  bounded env d t B fuel = Some answer ->
  (answer = true <-> typed env d t B) /\ (answer = false <-> ~ typed env d t B).
Proof.
  intros env d t B fuel answer H. rewrite budget_exact in H.
  destruct (needed env d t B <=? fuel); [|discriminate].
  inversion H; subst. rewrite <- checker_exact. destruct (check env d t B); intuition discriminate.
Qed.

Theorem sufficient : forall env d t B, exists n, forall fuel, n <= fuel ->
  bounded env d t B fuel = Some (check env d t B).
Proof.
  intros. exists (needed env d t B). intros fuel E. rewrite budget_exact, (proj2 (Nat.leb_le _ _) E).
  reflexivity.
Qed.

(* A single unsuffixed literal may inherit an expected machine width.
   No coercion changes an explicitly supplied width. *)
Definition recover (w : option width) (n : nat) (expected : ty) : option term :=
  match w, expected with
  | Some tag, _ => Some (Lit tag n)
  | None, Word tag => Some (Lit tag n)
  | _, _ => None
  end.

Theorem recovery : forall env d w n A,
  typed env d (Lit w n) A ->
  recover None n A = Some (Lit w n) /\ check env d (Lit w n) A = true.
Proof.
  intros env d w n A H. split; [|apply checker_exact; assumption].
  destruct H as [B [D C]]. inversion D; subst. inversion C; subst. reflexivity.
Qed.

End SourceTyping.
