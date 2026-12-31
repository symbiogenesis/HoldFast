(* SPDX-License-Identifier: Apache-2.0 *)
(* Instantiate [indexed calls](source_typing_calls.v#expression) at a caller.
   A replacement may synthesize a convertible type. Equations and motives
   shift with the caller's indices, and evidence remains local to its branch. *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
Require Import source_typing_index source_typing source_typing_beta source_typing_mixed.
Require Import source_typing_substitution source_typing_closures source_typing_transport source_typing_calls.
Import StableIndex SourceTyping SourceReduction MixedReduction BranchCalls.

Module BranchSubstitution.

Section Replace.
Context (s : sub).

Definition context (g : Branch.equations) :=
  map (fun xy => (replace s (fst xy), replace s (snd xy))) g.
Definition hop (c : Branch.hop) :=
  match c with
  | Branch.Cast p x y F => Branch.Cast p (replace s x) (replace s y) (subst (up s) F)
  end.

Fixpoint expression (f : nat -> Mixed.expr) t :=
  match t with
  | Plain a => Plain (transform replacement s f a)
  | Apply a b => Apply (expression f a) (expression f b)
  | Specialize a x => Specialize (expression f a) (replace s x)
  | Convert a steps B => Convert (expression f a) (map hop steps) (subst s B)
  end.

Theorem erased : forall f t,
  erase (expression f t) = transform replacement s f (erase t).
Proof.
  intros f t. induction t; cbn [erase expression transform]; congruence.
Qed.

Lemma predecessor : forall x y, Branch.predecessor x y ->
  Branch.predecessor (replace s x) (replace s y).
Proof. intros x y H. inversion H; constructor. Qed.

Theorem evidence : forall g p x y, Branch.proves g p x y ->
  Branch.proves (context g) p (replace s x) (replace s y).
Proof.
  intros g p x y H. induction H.
  - constructor. unfold context. rewrite nth_error_map, H. reflexivity.
  - constructor. assumption.
  - econstructor; eauto using predecessor.
Qed.

Theorem interpretation : forall g env h r,
  Branch.holds (context g) env h r <->
  Branch.holds g env h (fun i => interp env h r (s i)).
Proof.
  intros. unfold Branch.holds, context. rewrite Forall_map.
  assert (P : forall x, interp env h r (replace s x) =
    interp env h (fun i => interp env h r (s i)) x) by (intro; apply replace_interp; reflexivity).
  induction g as [|[x y] tail IH]; [easy|]. rewrite !Forall_cons_iff.
  cbn [fst snd]. now rewrite !P, IH.
Qed.

Context (d e : nat) (Sx : forall i, i < d -> scoped e (s i)).

Lemma scope : forall g, Branch.scoped_context g d -> Branch.scoped_context (context g) e.
Proof.
  intros g H. unfold Branch.scoped_context, context. rewrite Forall_map.
  induction H as [|[a b] t [A B] _ IH]; constructor; [split|assumption];
    cbn [fst snd] in *; eapply scoped_sub; eassumption.
Qed.

Context (env : signature).

Lemma path : forall g A steps B, Branch.path g env d A steps B ->
  forall A', same env A' (subst s A) ->
  Branch.path (context g) env e A' (map hop steps) (subst s B).
Proof.
  intros g A steps B D. induction D; intros A' E; cbn [map hop].
  - constructor. eapply same_trans; [exact E|apply same_sub; assumption].
  - econstructor.
    + apply evidence. exact H.
    + eapply SourceTyping.substitution; [eassumption|apply lift_scoped; exact Sx].
    + eapply same_trans; [exact E|]. rewrite <- commute_inst. apply same_sub. assumption.
    + apply IHD. rewrite commute_inst. apply same_refl.
Qed.

Context (g : Branch.equations) (G H : list ty) (f : nat -> Mixed.expr)
        (V : matches env e G s f H) (F : Mixed.valid_context e H).

Theorem derivation : forall t A, derives g env d G t A ->
  exists B, derives (context g) env e H (expression f t) B /\ same env B (subst s A).
Proof.
  intros t A D. induction D; cbn [expression subst].
  - destruct (MixedReduction.substitution env d G _ _ (exact_has _ _ _ _ _ H0) e H s f Sx V)
      as [B [T E]]. exists B. split; [constructor|]; assumption.
  - destruct IHD1 as [X [K E]]. destruct IHD2 as [Y [L U]]. inversion E; subst.
    eexists. split; [eapply Invoke; [exact K|exact L|]|assumption].
    eapply same_trans; [exact U|]. eapply same_trans; [apply same_sub; exact H0|].
    apply same_sym. assumption.
  - destruct IHD as [X [K E]]. inversion E; subst. rewrite commute_inst.
    eexists. split; [eapply Index; [exact K|eapply scoped_sub; eassumption]|apply same_sub; assumption].
  - destruct IHD as [X [K E]]. destruct H0 as [C [_ [L P]]].
    exists (subst s B). split; [eapply Chain; [exact K|]|apply same_refl].
    split; [apply scope; exact C|]. split; [eapply formed_result; eassumption|].
    split; [eapply SourceTyping.substitution; eassumption|eapply path; eassumption].
Qed.

Theorem accepted : forall t A, check g env d G t A = true ->
  check (context g) env e H (expression f t) (subst s A) = true.
Proof.
  intros t A T. apply checking in T. destruct T as [C [_ [B [K E]]]].
  apply checking. split; [apply scope; assumption|]. split; [assumption|].
  destruct (derivation _ _ K) as [X [D U]]. exists X. split; [assumption|].
  eapply same_trans; [exact U|apply same_sub; assumption].
Qed.

End Replace.

Theorem evaluation : forall g env d G t A, check g env d G t A = true ->
  forall e H s f, (forall i, i < d -> scoped e (s i)) ->
  matches env e G s f H -> Mixed.valid_context e H ->
  forall h r vs, Branch.holds g env h (fun i => interp env h r (s i)) ->
  Closures.closing env h r H vs ->
  exists v k, Closures.member env h (fun i => interp env h r (s i)) A v /\
    forall fuel, k <= fuel -> Closures.eval env h fuel r vs
      (Closures.Run (transform replacement s f (erase t))) = Some v.
Proof.
  intros g env d G t A D e H s f Sx V F h r vs E C.
  apply interpretation in E.
  pose proof (accepted s d e Sx env g G H f V F t A D) as K.
  destruct (BranchCalls.total _ _ _ _ h r vs E C _ _ K) as [v [k [M P]]].
  rewrite erased in P. exists v, k. split; [|assumption].
  apply (proj1 (Closures.substitute env h A s r _ (fun _ => eq_refl) v)). exact M.
Qed.

(* A written generic natural may differ syntactically from the recovered
   one. Agreement covers the supplied path and even unfinished evaluations. *)
Section Generic.
Context (g : Branch.equations) (env : signature) (d : nat) (G : list ty).

Lemma conversion : forall A steps B, Branch.accepted g env d A steps B ->
  forall C, same env C A -> Branch.accepted g env d C steps B.
Proof.
  intros A steps B [S [T [V D]]] C E. repeat split; try assumption.
  - apply (same_formed _ A _ (same_sym _ _ _ E)). assumption.
  - inversion D; subst.
    + constructor. eapply same_trans; eassumption.
    + econstructor; try eassumption. eapply same_trans; eassumption.
Qed.

Definition written f a x steps B := Convert (Apply (Specialize f x) a) steps B.

Theorem agreement : forall f a t, recover g env d G f a = Some t ->
  forall steps B, check g env d G (Convert t steps B) B = true ->
  forall x, (check g env d G (written f a x steps B) B = true <->
    exists y, infer g env d G a = Some (Vec y) /\ equivalent env x y) /\
  (check g env d G (written f a x steps B) B = true ->
    forall h r vs fuel, Closures.eval env h fuel r vs (Closures.Run (erase (written f a x steps B))) =
      Closures.eval env h fuel r vs (Closures.Run (erase (Convert t steps B)))).
Proof.
  intros f a t R steps B D x. apply recovery in R. inversion R as [y U F A]; subst.
  apply checking in D. destruct D as [S [V [T [K P]]]].
  pose proof (Index _ _ _ _ f y _ F (formed_result _ _ _ _ _ _ A V)) as Fy.
  assert (Original : derives g env d G (Apply (Specialize f y) a) (inst U y)).
  { eapply Invoke; [exact Fy|exact A|apply same_refl]. }
  assert (Nec : check g env d G (written f a x steps B) B = true -> equivalent env x y).
  { unfold check, written. cbn [infer].
    rewrite (proj2 (exact _ _ _ _ _ _) F), (proj2 (exact _ _ _ _ _ _) A).
    destruct (valid d x); [|rewrite Bool.andb_false_r; discriminate].
    cbn [inst subst replace]. destruct (converts env (Vec y) (Vec x)) eqn:E;
      [|rewrite Bool.andb_false_r; discriminate].
    apply converts_exact in E. apply same_sym in E. inversion E; subst. easy. }
  split.
  - split.
    + intro C. exists y. split; [apply exact; assumption|auto].
    + intros [z [H E]]. apply exact in A. rewrite H in A. inversion A; subst z.
      apply exact in H. pose proof (formed_result _ _ _ _ _ _ H V) as Y.
      assert (X : scoped d x).
      { apply (same_scope env d y x); [apply conversion_exact; apply conversion_exact in E; easy|exact Y]. }
      apply checking. split; [assumption|]. split; [assumption|]. exists B. split; [|apply same_refl].
      eapply Chain with (A := inst U x).
      * eapply Invoke; [exact (Index _ _ _ _ _ _ _ F X)|exact H|apply same_sym; constructor; exact E].
      * eapply conversion; [|apply equivalent_inst; exact E].
        inversion K; subst. apply exact in Original.
        match goal with
        | W : derives _ _ _ _ (Apply _ _) _ |- _ => apply exact in W; rewrite Original in W;
                                                     inversion W; subst; assumption
        end.
  - intros C h r vs [|[|fuel]]; try reflexivity.
    cbn [written erase Closures.eval]. rewrite (conversion_sound _ h r _ _ (Nec C)). reflexivity.
Qed.
End Generic.

End BranchSubstitution.
