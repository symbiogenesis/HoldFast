(* SPDX-License-Identifier: Apache-2.0 *)
(* [Mixed binders and structural recursion](../../docs/tooling/elaboration-prototype.md#types-calls-and-proofs).
   Natural indices and ordinary values have separate de Bruijn contexts.
   An ordinary value can have a dependent type but cannot occur in an index. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
Require Import source_typing_index source_typing source_typing_beta.
Import StableIndex SourceTyping SourceReduction ListNotations.

Module Mixed.

Inductive expr :=
| Var (i : nat)
| Fn (domain : ty) (body : expr)
| Call (fn arg : expr)
| Bind (body : expr)
| Supply (fn : expr) (x : ix)
| Pair (family : ty) (x : ix) (payload : expr)
| Unpack (result : ty) (pair body : expr)
| Rec (arg : ix) (motive : ty) (base body : expr)
| Build (x : ix)
| Extend (tail : expr)
| Refl (x : ix)
| ZeroRight (x : ix)
| Cast (proof data : expr)
| Absurd (proof : expr)
| Level (u : nat)
| Literal (w : width) (n : nat).

Definition context := list ty.
Definition valid_context d (g : context) := Forall (formed d) g.
Definition lift := subst shift.
Definition raise (g : context) := map lift g.
Definition next : sub :=
  fun i => match i with 0 => succ (LocalVar 0) | S j => LocalVar (S j) end.
Definition after := subst next.

Section Rules.
Context (env : signature).

(* In Rec the base must have type B[0]. In the other branch the predecessor
   k is a stable index and the only recursive input has type B[k]. The
   branch must return B[1+k]. No term can call the recursor on a peer. *)
Inductive derives : nat -> context -> expr -> ty -> Prop :=
| DVar : forall d g i A,
    nth_error g i = Some A -> derives d g (Var i) A
| DFn : forall d g A t B,
    formed d A -> derives d (A :: g) t B -> derives d g (Fn A t) (Arrow A B)
| DCall : forall d g f t A B C,
    derives d g f (Arrow A B) -> derives d g t C -> same env C A ->
    derives d g (Call f t) B
| DBind : forall d g t B,
    derives (S d) (raise g) t B -> derives d g (Bind t) (Pi B)
| DSupply : forall d g f x B,
    derives d g f (Pi B) -> scoped d x -> derives d g (Supply f x) (inst B x)
| DPair : forall d g B x t C,
    formed (S d) B -> scoped d x -> derives d g t C -> same env C (inst B x) ->
    derives d g (Pair B x t) (Sigma B)
| DUnpack : forall d g C p t B A,
    formed d C -> derives d g p (Sigma B) ->
    derives (S d) (B :: raise g) t A -> same env A (lift C) ->
    derives d g (Unpack C p t) C
| DRec : forall d g x B z t A C,
    scoped d x -> formed (S d) B ->
    derives d g z A -> same env A (inst B (K 0)) ->
    derives (S d) (B :: raise g) t C -> same env C (after B) ->
    derives d g (Rec x B z t) (inst B x)
| DBuild : forall d g x, scoped d x -> derives d g (Build x) (Vec x)
| DExtend : forall d g t x, derives d g t (Vec x) ->
    derives d g (Extend t) (Vec (succ x))
| DRefl : forall d g x, scoped d x -> derives d g (Refl x) (Eq x x)
| DZeroRight : forall d g x, scoped d x -> derives d g (ZeroRight x) (Eq (Add x (K 0)) x)
| DCast : forall d g p t x y z,
    derives d g p (Eq x y) -> derives d g t (Vec z) -> equivalent env z x ->
    derives d g (Cast p t) (Vec y)
| DAbsurd : forall d g p x y n,
    derives d g p (Eq x y) -> equivalent env x (K 0) -> equivalent env y (K (S n)) ->
    derives d g (Absurd p) Void
| DLevel : forall d g u, u < 8 -> derives d g (Level u) (Sort (S u))
| DLiteral : forall d g w n, fits w n = true -> derives d g (Literal w n) (Word w).

Definition typed d g t A := valid_context d g /\ exists B, derives d g t B /\ same env B A.

Fixpoint infer (d : nat) (g : context) (t : expr) : option ty :=
  match t with
  | Var i => nth_error g i
  | Fn A b =>
    if form d A then option_map (Arrow A) (infer d (A :: g) b) else None
  | Call f a =>
    match infer d g f, infer d g a with
    | Some (Arrow A B), Some C => if converts env C A then Some B else None
    | _, _ => None
    end
  | Bind b => option_map Pi (infer (S d) (raise g) b)
  | Supply f x =>
    match infer d g f with
    | Some (Pi B) => if valid d x then Some (inst B x) else None
    | _ => None
    end
  | Pair B x t =>
    match infer d g t with
    | Some C => if form (S d) B && valid d x && converts env C (inst B x)
                then Some (Sigma B) else None
    | _ => None
    end
  | Unpack C p t =>
    match infer d g p with
    | Some (Sigma B) =>
      match infer (S d) (B :: raise g) t with
      | Some A => if form d C && converts env A (lift C) then Some C else None
      | _ => None
      end
    | _ => None
    end
  | Rec x B z t =>
    match infer d g z, infer (S d) (B :: raise g) t with
    | Some A, Some C =>
        if valid d x && form (S d) B && converts env A (inst B (K 0)) && converts env C (after B)
        then Some (inst B x) else None
    | _, _ => None
    end
  | Build x => if valid d x then Some (Vec x) else None
  | Extend t => match infer d g t with Some (Vec x) => Some (Vec (succ x)) | _ => None end
  | Refl x => if valid d x then Some (Eq x x) else None
  | ZeroRight x => if valid d x then Some (Eq (Add x (K 0)) x) else None
  | Cast p t =>
    match infer d g p, infer d g t with
    | Some (Eq x y), Some (Vec z) => if conv env z x then Some (Vec y) else None
    | _, _ => None
    end
  | Absurd p =>
    match infer d g p with
    | Some (Eq x y) =>
      match norm env y with
      | K (S _) => if conv env x (K 0) then Some Void else None
      | _ => None
      end
    | _ => None
    end
  | Level u => if u <? 8 then Some (Sort (S u)) else None
  | Literal w n => if fits w n then Some (Word w) else None
  end.

Lemma complete : forall d g t A, derives d g t A -> infer d g t = Some A.
Proof.
  intros d g t A H. induction H; cbn [infer];
    repeat match goal with
    | E : infer _ _ _ = Some _ |- _ => rewrite E
    | E : scoped _ _ |- _ => apply valid_exact in E; rewrite E
    | E : formed _ _ |- _ => apply formation_exact in E; rewrite E
    | E : same env _ _ |- _ => apply converts_exact in E; rewrite E
    | E : equivalent env ?x ?y |- context [conv env ?x ?y] => apply conv_exact in E; rewrite E
    | E : equivalent env _ (K (S _)) |- _ => apply conversion_exact in E; rewrite E
    | E : fits _ _ = true |- _ => rewrite E
    | E : ?a < ?b |- context [Nat.ltb ?a ?b] => apply Nat.ltb_lt in E; rewrite E
    end; easy.
Qed.

Lemma sound : forall t d g A, infer d g t = Some A -> derives d g t A.
Proof.
  induction t; intros d g A E; cbn [infer] in E;
    repeat match type of E with
    | context [infer ?d ?g ?t] => destruct (infer d g t) as [?|] eqn:?; try discriminate
    | context [if ?b then _ else _] => destruct b eqn:?; try discriminate
    | context [match norm env ?x with _ => _ end] =>
        destruct (norm env x) as [[|]| | |] eqn:?; try discriminate
    | context [match ?T with _ => _ end] =>
        is_var T; destruct T; try discriminate
    end; try (solve [apply DVar; exact E]); inversion E; subst; clear E;
    repeat match goal with
    | H : _ && _ = true |- _ => apply andb_true_iff in H; destruct H
    | H : valid _ _ = true |- _ => apply valid_exact in H
    | H : form _ _ = true |- _ => apply formation_exact in H
    | H : converts _ _ _ = true |- _ => apply converts_exact in H
    | H : conv _ _ _ = true |- _ => apply conv_exact in H
    | H : (_ <? _) = true |- _ => apply Nat.ltb_lt in H
    end; econstructor; eauto.
  apply conversion_exact. cbn. eassumption.
Qed.

Theorem exact_synthesis : forall d g t A, infer d g t = Some A <-> derives d g t A.
Proof. split; [apply sound | apply complete]. Qed.

Definition check d g t A :=
  forallb (form d) g &&
  match infer d g t with Some B => converts env B A | None => false end.

Theorem checker_exact : forall d g t A, check d g t A = true <-> typed d g t A.
Proof.
  intros. unfold check, typed, valid_context. rewrite andb_true_iff, forallb_forall, Forall_forall.
  setoid_rewrite formation_exact.
  destruct (infer d g t) as [B|] eqn:E.
  - rewrite converts_exact. split.
    + intros [C S]. split; [assumption|]. exists B. split; [apply sound|]; assumption.
    + intros [C [X [D S]]]. apply complete in D. rewrite E in D. inversion D. easy.
  - split; [easy|]. intros [_ [X [D _]]]. apply complete in D. congruence.
Qed.

Theorem coherent : forall d g t A B,
  typed d g t A -> typed d g t B -> same env A B.
Proof.
  intros d g t A B [_ [U [D E]]] [_ [V [F G]]].
  apply complete in D, F. assert (U = V) by congruence. subst.
  apply same_exact in E, G. apply same_exact. congruence.
Qed.

Lemma raised : forall d g, valid_context d g -> valid_context (S d) (raise g).
Proof.
  intros d g H. induction H; cbn; constructor; [|assumption].
  eapply substitution; [exact H|]. cbn. intros. lia.
Qed.

Theorem valid_result : forall d g t A, derives d g t A -> valid_context d g -> formed d A.
Proof.
  intros d g t A D. induction D; intros Hc; cbn in *; try easy.
  - apply Forall_forall with (x := A) in Hc; [assumption|]. eapply nth_error_In. exact H.
  - split; [assumption|apply IHD; constructor; assumption].
  - apply IHD1 in Hc. easy.
  - apply IHD. apply raised. assumption.
  - eapply inst_formed; eauto.
  - eapply inst_formed; eauto.
  - split; [exact I|apply IHD; assumption].
  - apply IHD1 in Hc. easy.
Qed.

Theorem checked_formed : forall d g t A, check d g t A = true -> formed d A.
Proof.
  intros d g t A H. apply checker_exact in H. destruct H as [C [B [D E]]].
  apply (same_formed _ _ _ E). eapply valid_result; eassumption.
Qed.
End Rules.

(* Embed the [original terms](source_typing.v#term) by using a recursor
   with an unused recursive result for the original two-arm match. *)
Fixpoint embed (t : term) : expr :=
  match t with
  | Make x => Build x
  | Reflexive x => Refl x
  | RightZero x => ZeroRight x
  | Transport p v => Cast (embed p) (embed v)
  | Lambda b => Bind (embed b)
  | Apply f a => Supply (embed f) a
  | Match a l r => Rec a (Vec (LocalVar 0)) (embed l) (embed r)
  | Universe u => Level u
  | Lit w n => Literal w n
  | Impossible p => Absurd (embed p)
  end.

Lemma vec_conv : forall env C y, converts env C (Vec y) =
  match C with Vec x => conv env x y | _ => false end.
Proof.
  intros. apply Bool.eq_true_iff_eq. rewrite converts_exact, same_exact.
  destruct C; cbn [normalize]; try (split; discriminate).
  rewrite conv_exact, conversion_exact. split; congruence.
Qed.

Theorem conservative : forall env t d g,
  infer env d g (embed t) = SourceTyping.infer env d t.
Proof.
  intros env t. induction t; intros d g; cbn [infer embed SourceTyping.infer];
    try rewrite IHt; try rewrite IHt1, IHt2; try reflexivity.
  - replace (form (S d) (Vec (LocalVar 0))) with true by reflexivity.
    destruct (SourceTyping.infer env d t1) as [[| | | | | | |]|],
             (SourceTyping.infer env (S d) t2) as [[| | | | | | |]|];
      cbn [inst subst replace after next form valid];
      try rewrite !vec_conv; cbn beta iota; repeat rewrite Bool.andb_true_r || rewrite Bool.andb_false_r;
      reflexivity.
Qed.

(* [Contextual inference](../../docs/language/first-release.md#contextual-inference).
   An annotation can be removed if the expected type fixes its exact syntax.
   Omitted widths, value domains and pair families propagate through nested
   introductions. Explicit subexpressions are never changed. *)
Inductive surface :=
| Written (t : expr)
| Bare (n : nat)
| Function (body : surface)
| Indexed (body : surface)
| Pack (x : ix) (payload : surface).

Inductive omission : ty -> surface -> expr -> Prop :=
| Keep : forall A t, omission A (Written t) t
| OmitWidth : forall w n, omission (Word w) (Bare n) (Literal w n)
| OmitDomain : forall A B b t,
    omission B b t -> omission (Arrow A B) (Function b) (Fn A t)
| ThroughPi : forall B b t,
    omission B b t -> omission (Pi B) (Indexed b) (Bind t)
| OmitFamily : forall B b t x,
    omission (inst B x) b t -> omission (Sigma B) (Pack x b) (Pair B x t).

Fixpoint recover (A : ty) (q : surface) : option expr :=
  match q, A with
  | Written t, _ => Some t
  | Bare n, Word w => Some (Literal w n)
  | Function b, Arrow D B => option_map (Fn D) (recover B b)
  | Indexed b, Pi B => option_map Bind (recover B b)
  | Pack x b, Sigma B => option_map (Pair B x) (recover (inst B x) b)
  | _, _ => None
  end.

Theorem recovery : forall q A t, recover A q = Some t <-> omission A q t.
Proof.
  split.
  - revert A t. induction q; intros A u E; cbn [recover] in E.
    + inversion E. constructor.
    + destruct A; inversion E. constructor.
    + destruct A; try discriminate. destruct (recover A2 q) eqn:R; inversion E.
      constructor. apply IHq. exact R.
    + destruct A; try discriminate. destruct (recover A q) eqn:R; inversion E.
      constructor. apply IHq. exact R.
    + destruct A; try discriminate. destruct (recover (inst A x) q) eqn:R; inversion E.
      constructor. apply IHq. exact R.
  - intro O. induction O; cbn; try rewrite IHO; reflexivity.
Qed.

Fixpoint depth (t : expr) : nat :=
  match t with
  | Fn _ b | Bind b | Supply b _ | Pair _ _ b | Extend b | Absurd b => S (depth b)
  | Call x y | Unpack _ x y | Rec _ _ x y | Cast x y => S (Nat.max (depth x) (depth y))
  | _ => 1
  end.

(* As in [explicit checking](source_typing.v#bounded), fuel bounds term
   depth and final type conversion. It is independent of evaluation fuel. *)
Definition decide env d g q A fuel :=
  match recover A q with
  | None => Ambiguous
  | Some t =>
    if depth t <=? fuel then
      match infer env d g t with
      | None => Verdict false
      | Some B =>
        match reduce_at env fuel B, reduce_at env fuel A with
        | Some X, Some Y => Verdict (forallb (form d) g && if ty_dec X Y then true else false)
        | _, _ => Exhausted
        end
      end
    else Exhausted
  end.

Definition limit env d g t A :=
  Nat.max (depth t)
          (match infer env d g t with
           | Some B => Nat.max (reduction_depth B) (reduction_depth A)
           | None => 0
           end).

Theorem exact_budget : forall env d g q A t, omission A q t ->
  forall fuel, decide env d g q A fuel =
  if limit env d g t A <=? fuel then Verdict (check env d g t A) else Exhausted.
Proof.
  intros env d g q A t O fuel. apply recovery in O. unfold decide, check, limit.
  rewrite O, max_budget. destruct (depth t <=? fuel); [|reflexivity].
  destruct (infer env d g t) as [B|].
  - rewrite !reduce_exact, max_budget.
    destruct (reduction_depth B <=? fuel), (reduction_depth A <=? fuel); reflexivity.
  - rewrite Bool.andb_false_r. reflexivity.
Qed.

Theorem definitive : forall env d g q A fuel b, decide env d g q A fuel = Verdict b ->
  exists t, omission A q t /\ (b = true <-> typed env d g t A) /\ (b = false <-> ~typed env d g t A).
Proof.
  intros env d g q A fuel b E. destruct (recover A q) eqn:O.
  - apply recovery in O. rewrite (exact_budget _ _ _ _ _ _ O) in E.
    destruct (limit _ _ _ _ _ <=? fuel); [|discriminate]. inversion E; subst.
    exists e. split; [exact O|]. rewrite <- checker_exact.
    destruct (check env d g e A); intuition discriminate.
  - unfold decide in E. rewrite O in E. discriminate.
Qed.

Theorem sufficient : forall env d g A q t, omission A q t ->
  exists k, forall fuel, k <= fuel -> decide env d g q A fuel = Verdict (check env d g t A).
Proof.
  intros env d g A q t O. exists (limit env d g t A). intros fuel H.
  rewrite (exact_budget _ _ _ _ _ _ O), (proj2 (Nat.leb_le _ _) H). reflexivity.
Qed.

End Mixed.
