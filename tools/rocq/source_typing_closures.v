(* SPDX-License-Identifier: Apache-2.0 *)
(* Call-by-value evaluation for [mixed contexts](source_typing_mixed.v#expr).
   A closure saves both environments. Opaque globals receive an arbitrary
   natural interpretation here and remain opaque during conversion. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
Require Import source_typing_index source_typing source_typing_beta source_typing_mixed.
Import StableIndex SourceTyping SourceReduction Mixed ListNotations.

Module Closures.

Scheme All for list.

Inductive value :=
| Closure (rho : values) (locals : list value) (body : expr)
| Family (rho : values) (locals : list value) (body : expr)
| Packed (index : nat) (payload : value)
| Data (len : nat)
| Evidence (n : nat)
| Tag (u : nat)
| WordValue (w : width) (n : nat).

Inductive job :=
| Run (t : expr)
| Loop (n : nat) (base body : expr).

Section Evaluation.
Context (env : signature) (hidden : values).
Local Abbreviation denote := (interp env hidden).

Fixpoint eval (fuel : nat) (rho : values) (vs : list value) (task : job) : option value :=
  match fuel with
  | 0 => None
  | S budget =>
    match task with
    | Run t =>
      match t with
      | Var i => nth_error vs i
      | Fn _ body => Some (Closure rho vs body)
      | Call f x =>
        match eval budget rho vs (Run f), eval budget rho vs (Run x) with
        | Some (Closure r us body), Some v => eval budget r (v :: us) (Run body)
        | _, _ => None
        end
      | Bind body => Some (Family rho vs body)
      | Supply f x =>
        match eval budget rho vs (Run f) with
        | Some (Family r us body) => eval budget (push (denote rho x) r) us (Run body)
        | _ => None
        end
      | Pair _ x a => option_map (Packed (denote rho x)) (eval budget rho vs (Run a))
      | Unpack _ p body =>
        match eval budget rho vs (Run p) with
        | Some (Packed n v) => eval budget (push n rho) (v :: vs) (Run body)
        | _ => None
        end
      | Rec x _ z s => eval budget rho vs (Loop (denote rho x) z s)
      | Build x => Some (Data (denote rho x))
      | Extend a =>
        match eval budget rho vs (Run a) with
        | Some (Data n) => Some (Data (S n))
        | _ => None
        end
      | Refl x | ZeroRight x => Some (Evidence (denote rho x))
      | Cast p a =>
        match eval budget rho vs (Run p) with
        | Some (Evidence _) => eval budget rho vs (Run a)
        | _ => None
        end
      | Absurd _ => None
      | Level u => Some (Tag u)
      | Literal w n => Some (WordValue w n)
      end
    | Loop 0 z _ => eval budget rho vs (Run z)
    | Loop (S k) z s =>
      match eval budget rho vs (Loop k z s) with
      | Some v => eval budget (push k rho) (v :: vs) (Run s)
      | None => None
      end
    end
  end.

Lemma larger : forall k r vs j v, eval k r vs j = Some v ->
  forall n, k <= n -> eval n r vs j = Some v.
Proof.
  induction k as [|k IH]; intros r vs j v E [|n] H; try discriminate; try lia.
  assert (L : k <= n) by lia.
  destruct j as [[]|[|] z s]; cbn [eval] in *;
    repeat match type of E with
    | context [match eval k ?a ?b ?c with _ => _ end] =>
      let R := fresh "Result" in
      destruct (eval k a b c) as [?|] eqn:R; try discriminate;
      rewrite (IH _ _ _ _ R n L)
    | context [option_map _ (eval k ?a ?b ?c)] =>
      let R := fresh "Result" in
      destruct (eval k a b c) as [?|] eqn:R; try discriminate;
      rewrite (IH _ _ _ _ R n L)
    | context [match ?T with _ => _ end] => is_var T; destruct T; try discriminate
    end; try assumption; eapply IH; eassumption.
Qed.

Definition finishes rho vs j v := exists fuel, eval fuel rho vs j = Some v.

Lemma unique : forall r vs j u v,
  finishes r vs j u -> finishes r vs j v -> u = v.
Proof.
  intros r vs j u v [k E] [n F].
  pose proof (larger _ _ _ _ _ E (k+n) ltac:(lia)).
  pose proof (larger _ _ _ _ _ F (k+n) ltac:(lia)).
  congruence.
Qed.

Fixpoint member (r : values) (A : ty) (v : value) : Prop :=
  match A with
  | Vec x => v = Data (denote r x)
  | Eq x y => denote r x = denote r y /\ v = Evidence (denote r y)
  | Pi B => exists q us t, v = Family q us t /\
      forall n, exists w, finishes (push n q) us (Run t) w /\ member (push n r) B w
  | Arrow A B => exists q us t, v = Closure q us t /\
      forall u, member r A u -> exists w, finishes q (u :: us) (Run t) w /\ member r B w
  | Sigma B => exists n u, v = Packed n u /\ member (push n r) B u
  | Sort u => exists l, u = S l /\ l < 8 /\ v = Tag l
  | Word w => exists n, v = WordValue w n /\ fits w n = true
  | Void => False
  end.

Lemma respects : forall A B, same env A B -> forall r v, member r A v <-> member r B v.
Proof.
  intros A B H. induction H; intros r v; cbn; try easy.
  - rewrite (conversion_sound _ hidden r _ _ H). easy.
  - rewrite (conversion_sound _ hidden r _ _ H), (conversion_sound _ hidden r _ _ H0). easy.
  - setoid_rewrite IHsame. easy.
  - setoid_rewrite IHsame1. setoid_rewrite IHsame2. easy.
  - setoid_rewrite IHsame. easy.
Qed.

Lemma substitute : forall A s r q, (forall i, denote r (s i) = q i) ->
  forall v, member r (subst s A) v <-> member q A v.
Proof.
  induction A; intros s r q E v; cbn [subst member]; try easy;
    assert (U : forall n i, denote (push n r) (up s i) = push n q i)
      by (intros n [|i]; cbn; [reflexivity|rewrite <- E; apply replace_interp; reflexivity]).
  - rewrite (replace_interp _ _ _ _ _ _ E). easy.
  - rewrite !(replace_interp _ _ _ _ _ _ E). easy.
  - setoid_rewrite (fun n => IHA _ _ _ (U n)). easy.
  - setoid_rewrite (IHA1 _ _ _ E). setoid_rewrite (IHA2 _ _ _ E). easy.
  - setoid_rewrite (fun n => IHA _ _ _ (U n)). easy.
Qed.

Lemma instance : forall B x r v, member r (inst B x) v <-> member (push (denote r x) r) B v.
Proof. intros. apply substitute. intros [|i]; reflexivity. Qed.

Lemma lifted : forall B n r v, member (push n r) (lift B) v <-> member r B v.
Proof. intros. apply substitute. reflexivity. Qed.

Lemma successor : forall B n r v, member (push n r) (after B) v <-> member (push (S n) r) B v.
Proof. intros. apply substitute. intros [|i]; reflexivity. Qed.

Definition closing r g vs := Forall2 (member r) g vs.

Lemma lift_closing : forall r g vs n, closing r g vs -> closing (push n r) (raise g) vs.
Proof.
  intros r g vs n C. induction C; cbn; constructor; [apply lifted|]; assumption.
Qed.

Lemma lookup : forall r g vs, closing r g vs -> forall i A, nth_error g i = Some A ->
  exists v, nth_error vs i = Some v /\ member r A v.
Proof.
  intros r g vs C. induction C; intros [|i] A E; cbn in E; try discriminate.
  - inversion E. subst. eexists. easy.
  - eapply IHC. exact E.
Qed.

(* Membership for a function tests every argument in its domain. The
   predecessor case uses induction on the actual argument, independently of
   the syntactic induction for the base and step expressions. *)
Theorem fundamental : forall d g t A, derives env d g t A ->
  forall r vs, closing r g vs -> exists v, finishes r vs (Run t) v /\ member r A v.
Proof.
  intros d g t A D. induction D; intros r vs Hc.
  - destruct (lookup _ _ _ Hc _ _ H) as [v [E V]].
    exists v. split; [exists 1; exact E|assumption].
  - exists (Closure r vs t). split; [exists 1; reflexivity|].
    exists r, vs, t. split; [reflexivity|]. intros u U. apply IHD. constructor; assumption.
  - destruct (IHD1 _ _ Hc) as [f' [[k E] [q [us [body [-> F]]]]]].
    destruct (IHD2 _ _ Hc) as [u [[j L] U]].
    apply (respects _ _ H) in U.
    destruct (F _ U) as [w [[m P] W]]. exists w. split; [|exact W].
    exists (S (k + j + m)). cbn [eval].
    rewrite (larger _ _ _ _ _ E (k+j+m) ltac:(lia)), (larger _ _ _ _ _ L (k+j+m) ltac:(lia)).
    eapply larger; [exact P|lia].
  - exists (Family r vs t). split; [exists 1; reflexivity|].
    exists r, vs, t. split; [reflexivity|]. intros n. apply IHD. apply lift_closing. exact Hc.
  - destruct (IHD _ _ Hc) as [f' [[k E] [q [us [body [-> F]]]]]].
    destruct (F (denote r x)) as [w [[m P] W]].
    exists w. split; [|apply instance; assumption].
    exists (S (k + m)). cbn [eval]. rewrite (larger _ _ _ _ _ E (k+m) ltac:(lia)).
    eapply larger; [exact P|lia].
  - destruct (IHD _ _ Hc) as [u [[k E] U]].
    exists (Packed (denote r x) u). split.
    + exists (S k). cbn [eval]. rewrite E. reflexivity.
    + exists (denote r x), u. split; [reflexivity|]. apply instance. apply (respects _ _ H1), U.
  - destruct (IHD1 _ _ Hc) as [p' [[k E] [n [u [-> U]]]]].
    assert (C' : closing (push n r) (B :: raise g) (u :: vs))
      by (constructor; [assumption|apply lift_closing; assumption]).
    destruct (IHD2 _ _ C') as [w [[m P] W]].
    exists w. split.
    + exists (S (k + m)). cbn [eval]. rewrite (larger _ _ _ _ _ E (k+m) ltac:(lia)).
      eapply larger; [exact P|lia].
    + apply (lifted _ n), (respects _ _ H0), W.
  - assert (total : forall n, exists v, finishes r vs (Loop n z t) v /\ member (push n r) B v).
    { induction n as [|n IH].
      - destruct (IHD1 _ _ Hc) as [w [[k E] W]].
        exists w. split; [exists (S k); exact E|].
        apply (instance _ (K 0)), (respects _ _ H1), W.
      - destruct IH as [u [[k E] U]].
        assert (C' : closing (push n r) (B :: raise g) (u :: vs))
          by (constructor; [assumption|apply lift_closing; assumption]).
        destruct (IHD2 _ _ C') as [w [[m P] W]].
        exists w. split.
        + exists (S (k + m)). cbn [eval]. rewrite (larger _ _ _ _ _ E (k+m) ltac:(lia)).
          eapply larger; [exact P|lia].
        + apply successor, (respects _ _ H2), W. }
    destruct (total (denote r x)) as [w [[k E] W]].
    exists w. split; [exists (S k); exact E|apply instance; assumption].
  - exists (Data (denote r x)). split; [exists 1|]; reflexivity.
  - destruct (IHD _ _ Hc) as [u [[k E] U]]. cbn [member] in U. subst u.
    exists (Data (S (denote r x))). split; [exists (S k); cbn [eval]; rewrite E|]; reflexivity.
  - exists (Evidence (denote r x)). split; [exists 1|split]; reflexivity.
  - exists (Evidence (denote r x)). split; [exists 1; reflexivity|].
    split; [cbn; apply Nat.add_0_r|reflexivity].
  - destruct (IHD1 _ _ Hc) as [u [[k E] [XY ->]]].
    destruct (IHD2 _ _ Hc) as [w [[m P] W]].
    exists w. split.
    + exists (S (k + m)). cbn [eval]. rewrite (larger _ _ _ _ _ E (k+m) ltac:(lia)).
      eapply larger; [exact P|lia].
    + cbn [member] in *. rewrite <- XY, <- (conversion_sound _ hidden r _ _ H). exact W.
  - destruct (IHD _ _ Hc) as [u [_ [XY _]]].
    rewrite (conversion_sound _ hidden r _ _ H), (conversion_sound _ hidden r _ _ H0) in XY.
    discriminate.
  - exists (Tag u). split; [exists 1; reflexivity|exists u; easy].
  - exists (WordValue w n). split; [exists 1; reflexivity|exists n; easy].
Qed.

Theorem total : forall d g t A, check env d g t A = true ->
  forall r vs, closing r g vs -> exists v k,
    member r A v /\ forall fuel, k <= fuel -> eval fuel r vs (Run t) = Some v.
Proof.
  intros d g t A H r vs Hc. apply checker_exact in H. destruct H as [_ [B [D E]]].
  destruct (fundamental _ _ _ _ D _ _ Hc) as [v [[k P] V]].
  exists v, k. split; [apply (respects _ _ E); exact V|]. eapply larger. exact P.
Qed.

Theorem preserves : forall d g t A, check env d g t A = true ->
  forall r vs, closing r g vs -> forall v k, eval k r vs (Run t) = Some v -> member r A v.
Proof.
  intros d g t A H r vs Hc v k E.
  destruct (total _ _ _ _ H _ _ Hc) as [w [m [W F]]].
  assert (v = w) by (eapply unique; [exists k; exact E|exists m; apply F; lia]).
  subst. exact W.
Qed.

End Evaluation.

Definition empty : values := fun _ => 0.

Theorem consistent : forall env t, ~ typed env 0 [] t Void.
Proof.
  intros env t D. apply checker_exact in D.
  destruct (total env empty _ _ _ _ D empty [] (Forall2_nil _)) as [v [k [H _]]].
  exact H.
Qed.

Theorem canonical : forall env t x, check env 0 [] t (Vec x) = true ->
  transparent env x -> exists n, norm env x = K n /\
  forall h, exists k, forall fuel, k <= fuel -> eval env h fuel empty [] (Run t) = Some (Data n).
Proof.
  intros env t x D T.
  pose proof (checked_formed _ _ _ _ _ D) as C.
  destruct (StableIndex.canonical _ _ C T) as [n N].
  exists n. split; [exact N|]. intros h.
  destruct (total env h _ _ _ _ D empty [] (Forall2_nil _)) as [v [k [M E]]].
  cbn [member] in M. rewrite (reduces_sound _ h empty _ _ (reaches env x)), N in M.
  exists k. subst. exact E.
Qed.

End Closures.
