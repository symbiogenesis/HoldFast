(* SPDX-License-Identifier: Apache-2.0 *)
(* Syntactic substitution and preservation for the principal redexes of
   [the explicit fragment](source_typing.v). *)
From Stdlib Require Import Arith.PeanoNat Lia.
Require Import source_typing_index source_typing.
Import StableIndex SourceTyping.

Module SourceReduction.

Definition sub := nat -> ix.
Definition shift : sub := fun j => LocalVar (S j).
Definition plug (x : ix) : sub := fun i => match i with 0 => x | S k => LocalVar k end.

Lemma up_shift : forall x s, replace (up s) (replace shift x) = replace shift (replace s x).
Proof. induction x; intros s; cbn; try reflexivity. rewrite IHx1, IHx2. reflexivity. Qed.

Lemma plug_shift : forall x y, replace (plug y) (replace shift x) = x.
Proof. induction x; intros y; cbn; try reflexivity. rewrite IHx1, IHx2. reflexivity. Qed.

Definition commutes (p q r s : sub) :=
  forall i, replace p (q i) = replace r (s i).

Lemma under : forall p q r s, commutes p q r s -> commutes (up p) (up q) (up r) (up s).
Proof.
  intros p q r s E [|i]; [reflexivity|].
  change (replace (up p) (replace shift (q i)) = replace (up r) (replace shift (s i))).
  rewrite !up_shift, E. reflexivity.
Qed.

Lemma exchange_ix : forall x p q r s, commutes p q r s ->
  replace p (replace q x) = replace r (replace s x).
Proof.
  induction x; intros p q r s H; cbn; try reflexivity; [apply H|].
  rewrite (IHx1 _ _ _ _ H), (IHx2 _ _ _ _ H). reflexivity.
Qed.

Lemma exchange : forall A p q r s, commutes p q r s ->
  subst p (subst q A) = subst r (subst s A).
Proof.
  induction A; intros p q r s H; cbn; try reflexivity;
    first [rewrite !(exchange_ix _ _ _ _ _ H); reflexivity
          | apply f_equal, IHA, under; assumption
          | rewrite (IHA1 _ _ _ _ H), (IHA2 _ _ _ _ H); reflexivity].
Qed.

Theorem commute_inst : forall B s x,
  subst s (inst B x) = inst (subst (up s) B) (replace s x).
Proof.
  intros. apply exchange. intros [|i]; [reflexivity|].
  symmetry. apply plug_shift.
Qed.

Lemma lift_scoped : forall d e s, (forall i, i < d -> scoped e (s i)) ->
  forall i, i < S d -> scoped (S e) (up s i).
Proof.
  intros d e s H [|i] I; cbn; [lia|].
  apply (replace_scoped _ e); [apply H; lia|]. cbn. intros. lia.
Qed.

Lemma replace_step : forall env s x y, step env x y -> step env (replace s x) (replace s y).
Proof. intros env s x y H. induction H; cbn; constructor; assumption. Qed.

Lemma replace_steps : forall env s x y, reduces env x y ->
  reduces env (replace s x) (replace s y).
Proof.
  intros env s x y H. induction H; [constructor|].
  eapply More; [apply replace_step; eassumption|assumption].
Qed.

Lemma replace_equiv : forall env s x y, equivalent env x y ->
  equivalent env (replace s x) (replace s y).
Proof.
  intros env s x y [z [A B]]. exists (replace s z). split; apply replace_steps; assumption.
Qed.

Fixpoint substitute (s : sub) (t : term) : term :=
  match t with
  | Make x => Make (replace s x)
  | Reflexive x => Reflexive (replace s x)
  | RightZero x => RightZero (replace s x)
  | Transport p v => Transport (substitute s p) (substitute s v)
  | Lambda body => Lambda (substitute (up s) body)
  | Apply f x => Apply (substitute s f) (replace s x)
  | Match a l r => Match (replace s a) (substitute s l) (substitute (up s) r)
  | Impossible p => Impossible (substitute s p)
  | _ => t
  end.

Theorem substitutive : forall env d t A, derives env d t A ->
  forall e s, (forall i, i < d -> scoped e (s i)) ->
  derives env e (substitute s t) (subst s A).
Proof.
  intros env d t A H. induction H; intros e s C; cbn [substitute subst replace].
  - constructor. eapply replace_scoped; eassumption.
  - constructor. eapply replace_scoped; eassumption.
  - constructor. eapply replace_scoped; eassumption.
  - eapply DCast; [apply IHderives1 | apply IHderives2 | apply replace_equiv]; assumption.
  - constructor. apply IHderives. apply lift_scoped. assumption.
  - rewrite commute_inst. apply DApply; [apply IHderives; assumption|].
    eapply replace_scoped; eassumption.
  - eapply DMatch with (x := replace s x) (y := replace (up s) y).
    + eapply replace_scoped; eassumption.
    + apply IHderives1. assumption.
    + exact (replace_equiv _ s _ _ H1).
    + apply IHderives2. apply lift_scoped. assumption.
    + exact (replace_equiv _ (up s) _ _ H3).
  - constructor. assumption.
  - constructor. assumption.
  - eapply DImpossible with (x := replace s x) (y := replace s y) (n := n).
    + apply IHderives. assumption.
    + exact (replace_equiv _ s _ _ H0).
    + exact (replace_equiv _ s _ _ H1).
Qed.

Theorem instantiate_term : forall env d t B x, derives env (S d) t B -> scoped d x ->
  derives env d (substitute (plug x) t) (inst B x).
Proof.
  intros env d t B x H Sx. eapply substitutive; [exact H |].
  intros [|i] E; cbn; [exact Sx|lia].
Qed.

Inductive principal (env : signature) : term -> term -> Prop :=
| Beta : forall t x, principal env (Apply (Lambda t) x) (substitute (plug x) t)
| CastReflexive : forall x v, principal env (Transport (Reflexive x) v) v
| CastZero : forall x v n, norm env x = K n -> principal env (Transport (RightZero x) v) v
| CaseZero : forall x l r, norm env x = K 0 -> principal env (Match x l r) l
| CaseSucc : forall x n l r, norm env x = K (S n) ->
    principal env (Match x l r) (substitute (plug (K n)) r).

Theorem preservation : forall env d t t' A,
  principal env t t' -> typed env d t A -> typed env d t' A.
Proof.
  intros env d t t' A R [B [H C]]. inversion R; subst; inversion H; subst.
  - match goal with L : derives _ _ (Lambda _) _ |- _ => inversion L; subst end.
    eexists. split; [eapply instantiate_term; eassumption | assumption].
  - match goal with L : derives _ _ (Reflexive _) _ |- _ => inversion L; subst end.
    eexists. split; [eassumption|]. apply same_exact. apply same_exact in C.
    match goal with E : equivalent _ _ _ |- _ => apply conversion_exact in E end.
    cbn in *. congruence.
  - match goal with L : derives _ _ (RightZero _) _ |- _ => inversion L; subst end.
    eexists. split; [eassumption|]. apply same_exact. apply same_exact in C.
    match goal with E : equivalent _ _ _ |- _ => apply conversion_exact in E end.
    cbn in *. match goal with
    | N : norm _ ?x = K ?n, E : norm _ _ = plus _ _ |- _ =>
        rewrite N in E; cbn in E; rewrite Nat.add_0_r in E
    end. congruence.
  - eexists. split; [eassumption|]. apply same_exact. apply same_exact in C.
    match goal with E : equivalent _ _ (K 0) |- _ => apply conversion_exact in E end.
    cbn in *. congruence.
  - match goal with
    | B : derives _ (S _) _ (Vec ?j), E : equivalent _ ?j (succ (LocalVar 0)) |- _ =>
      exists (inst (Vec j) (K n)); split;
        [apply instantiate_term; [exact B|exact I] |];
      pose proof (replace_equiv _ (plug (K n)) _ _ E) as L
    end.
    apply same_exact. apply same_exact in C. apply conversion_exact in L.
    unfold plug in L. unfold inst. cbn in *. rewrite L.
    rewrite <- C. match goal with E : norm _ _ = K (S n) |- _ => rewrite E end.
    reflexivity.
Qed.


(* Closed evaluation keeps the proof argument of transport. Closed
   functions return a body with its natural binder still in scope. *)
Inductive evaluates (env : signature) : term -> term -> Prop :=
| EData : forall x n, norm env x = K n -> evaluates env (Make x) (Make (K n))
| ERefl : forall x n, norm env x = K n -> evaluates env (Reflexive x) (Reflexive (K n))
| EZero : forall x n, norm env x = K n -> evaluates env (RightZero x) (Reflexive (K n))
| ECast : forall p t n v, evaluates env p (Reflexive (K n)) -> evaluates env t v ->
    evaluates env (Transport p t) v
| ELambda : forall t, evaluates env (Lambda t) (Lambda t)
| EApply : forall f x b v, evaluates env f (Lambda b) ->
    evaluates env (substitute (plug x) b) v -> evaluates env (Apply f x) v
| EZeroCase : forall x l r v, norm env x = K 0 -> evaluates env l v ->
    evaluates env (Match x l r) v
| ESuccCase : forall x l r n v, norm env x = K (S n) ->
    evaluates env (substitute (plug (K n)) r) v -> evaluates env (Match x l r) v
| ESort : forall u, evaluates env (Universe u) (Universe u)
| EWord : forall w n, evaluates env (Lit w n) (Lit w n).

Fixpoint size (t : term) : nat :=
  match t with
  | Transport l r | Match _ l r => S (size l + size r)
  | Apply f _ | Lambda f | Impossible f => S (size f)
  | _ => 1
  end.

Lemma size_subst : forall t s, size (substitute s t) = size t.
Proof.
  induction t; intros s; cbn; repeat match goal with
    | H : forall s, size (substitute s ?t) = size ?t |- context [size (substitute _ ?t)] => rewrite H
    end; reflexivity.
Qed.

Definition value_at env A v : Prop :=
  match A with
  | Vec x => exists n, norm env x = K n /\ v = Make (K n)
  | Eq x y => exists n, norm env x = K n /\ norm env y = K n /\ v = Reflexive (K n)
  | Pi B => exists b, v = Lambda b /\ derives env 1 b B
  | Arrow _ _ | Sigma _ => False
  | Word w => exists n, v = Lit w n /\ fits w n = true
  | Sort level => exists u, level = S u /\ v = Universe u
  | Void => False
  end.

Definition clear (env : signature) := forall i, exists n, env i = Some n.

Lemma known_index : forall env, clear env -> forall x, scoped 0 x -> exists n, norm env x = K n.
Proof.
  intros env H x C. apply canonical; [assumption|].
  clear C. induction x; cbn; easy.
Qed.

Definition finishes env t A :=
  exists v, evaluates env t v /\ size v <= size t /\ value_at env A v.

Theorem canonicity : forall env, clear env -> forall t A, derives env 0 t A -> finishes env t A.
Proof.
  intros env T.
  assert (F : forall fuel d t A, derives env d t A -> d = 0 -> size t < fuel -> finishes env t A).
  { induction fuel as [|fuel IH]; intros d t A H D W; [lia|].
    destruct H; subst d; cbn [size] in W.
    - destruct (known_index _ T x H) as [n N].
      exists (Make (K n)). split; [constructor; exact N|].
      split; [constructor|]. exists n. easy.
    - destruct (known_index _ T x H) as [n N].
      exists (Reflexive (K n)). split; [constructor; exact N|].
      split; [constructor|]. exists n. easy.
    - destruct (known_index _ T x H) as [n N].
      exists (Reflexive (K n)). split; [constructor; exact N|].
      split; [constructor|]. exists n. cbn. rewrite N. cbn. rewrite Nat.add_0_r. easy.
    - destruct (IH _ _ _ H eq_refl ltac:(lia)) as [u [P [_ [n [X [Y U]]]]]].
      destruct (IH _ _ _ H0 eq_refl ltac:(lia)) as [w [V [B [m [Z E]]]]].
      apply conversion_exact in H1. assert (m = n) by congruence. subst m u.
      exists w. split; [eapply ECast; eassumption|].
      split; [cbn; lia|]. exists n. easy.
    - exists (Lambda body). split; [constructor|]. split; [constructor|].
      exists body. easy.
    - destruct (IH _ _ _ H eq_refl ltac:(lia)) as [u [F [U [b [E G]]]]].
      subst u. cbn in U.
      pose proof (instantiate_term _ _ _ _ _ G H0) as D.
      destruct (IH _ _ _ D eq_refl ltac:(rewrite size_subst; lia)) as [v [V [Bnd R]]].
      exists v. split; [eapply EApply; eassumption|]. split; [|assumption].
      rewrite size_subst in Bnd. cbn. lia.
    - destruct (known_index _ T a H) as [[|n] E].
      + destruct (IH _ _ _ H0 eq_refl ltac:(lia)) as [u [L [B [m [M U]]]]].
        apply conversion_exact in H1. cbn in H1.
        exists u. split; [eapply EZeroCase; eassumption|].
        split; [cbn; lia|]. exists m. split; congruence.
      + pose proof (instantiate_term _ _ _ _ (K n) H2 I) as D.
        destruct (IH _ _ _ D eq_refl ltac:(rewrite size_subst; lia)) as [u [R [B [m [M U]]]]].
        pose proof (replace_equiv _ (plug (K n)) _ _ H3) as L.
        apply conversion_exact in L. unfold inst in M. unfold plug in L. cbn in M, L.
        exists u. split; [eapply ESuccCase; eassumption|].
        split; [rewrite size_subst in B; cbn; lia|]. exists m. split; congruence.
    - exists (Universe u). split; [constructor|]. split; [constructor|]. exists u. easy.
    - exists (Lit w n). split; [constructor|]. split; [constructor|].
      exists n. split; [reflexivity|]. apply Nat.ltb_lt. exact H.
    - destruct (IH _ _ _ H eq_refl ltac:(lia)) as [u [_ [_ [m [X [Y _]]]]]].
      apply conversion_exact in H0, H1. cbn in H0, H1. congruence.
  }
  intros t A D. eapply (F (S (size t)) 0); [exact D|reflexivity|lia].
Qed.

Lemma step_closed : forall env d x y, step env x y -> scoped d y -> scoped d x.
Proof. intros env d x y E. induction E; cbn; intuition. Qed.

Lemma same_scope : forall env d x y, equivalent env x y -> scoped d x -> scoped d y.
Proof.
  intros env d x y [z [X Y]] H.
  assert (R : forall a b, reduces env a b -> (scoped d a <-> scoped d b)).
  { intros a b C. induction C; [easy|].
    rewrite <- IHC. split; [eapply subject_reduction|eapply step_closed]; eassumption. }
  apply (proj2 (R _ _ Y)), (proj1 (R _ _ X)), H.
Qed.

Lemma same_formed : forall env A B, same env A B -> forall d, formed d A -> formed d B.
Proof.
  intros env A B H. induction H; intros d K; cbn in *; try assumption.
  - eapply same_scope; eassumption.
  - destruct K. split; eapply same_scope; eassumption.
  - apply IHsame. assumption.
  - destruct K. split; auto.
  - apply IHsame. assumption.
Qed.

Theorem accepted_formed : forall env d t A, check env d t A = true -> formed d A.
Proof.
  intros env d t A H. apply checker_exact in H. destruct H as [B [C E]].
  apply (same_formed _ _ _ E). eapply derivation_formed. exact C.
Qed.

Theorem deterministic : forall env t v, evaluates env t v ->
  forall w, evaluates env t w -> v = w.
Proof.
  intros env t v H. induction H; intros result D; inversion D; subst; try congruence.
  - apply IHevaluates2. assumption.
  - match goal with
    | P : evaluates _ _ (Lambda _) |- _ => specialize (IHevaluates1 _ P);
        inversion IHevaluates1; subst
    end.
    apply IHevaluates2. assumption.
  - apply IHevaluates. assumption.
  - match goal with
    | A : norm _ _ = K (S ?i), B : norm _ _ = K (S ?j) |- _ =>
        assert (i = j) by congruence; subst
    end.
    apply IHevaluates. assumption.
Qed.

Theorem closed_data : forall env, clear env -> forall t x,
  check env 0 t (Vec x) = true ->
  exists n, norm env x = K n /\ evaluates env t (Make (K n)) /\
            forall v, evaluates env t v -> v = Make (K n).
Proof.
  intros env T t x A. apply checker_exact in A. destruct A as [B [D E]].
  inversion E; subst.
  destruct (canonicity _ T _ _ D) as [v [V [_ [n [N W]]]]]. subst v.
  exists n. split; [|split; [assumption|intros; eapply deterministic; eassumption]].
  match goal with P : equivalent _ _ _ |- _ => apply conversion_exact in P end.
  congruence.
Qed.

(* Explicit input decisions are distinct from editor requests with an
   unresolved goal, missing width evidence or a construct outside the core. *)
Inductive request :=
| Explicit (t : term)
| Unsuffixed (n : nat)
| OpenGoal
| OtherLanguage.

Inductive reply :=
| Verdict (accepted : bool)
| MissingProof
| Ambiguous
| Unsupported
| Exhausted.

Definition answer env d t A fuel :=
  match bounded env d t A fuel with Some b => Verdict b | None => Exhausted end.

Definition decide env d q A fuel :=
  match q with
  | Explicit t => answer env d t A fuel
  | Unsuffixed n =>
      match recover None n A with
      | Some t => answer env d t A fuel
      | None => Ambiguous
      end
  | OpenGoal => MissingProof
  | OtherLanguage => Unsupported
  end.

Theorem recovery_agreement : forall env d w n A, typed env d (Lit w n) A ->
  forall fuel, decide env d (Unsuffixed n) A fuel = decide env d (Explicit (Lit w n)) A fuel.
Proof.
  intros env d w n A H fuel. cbn [decide].
  rewrite (proj1 (recovery _ _ _ _ _ H)). reflexivity.
Qed.

End SourceReduction.
