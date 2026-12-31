(* SPDX-License-Identifier: Apache-2.0 *)
(* Finite annotation output for the [bounded loop rules](source_contracts.v#generate).
   Save the remaining iterations of each enclosing loop, innermost first. *)
From Stdlib Require Import List Bool PeanoNat Lia.
Require Import source_contracts source_contracts_manifest source_contracts_locals.
Import ListNotations Contracts Locals.

Module Tables.
Section Syntax.
Context (fields : list nat).
Local Abbreviation state := (store fields).
Definition block := list (history * list (predicate fields)).

Fixpoint lookup (rows : block) h j :=
  match rows with
  | [] => Const fields false
  | (key,values)::rest =>
      if list_eq_dec Nat.eq_dec h key then nth j values (Const fields false)
      else lookup rest h j
  end.

Definition write (inv : invariant fields) (contexts : list history) n : block :=
  map (fun h => (h,map (inv h) (seq 0 (S n)))) contexts.

Lemma cell inv contexts n h j :
  In h contexts -> j <= n -> lookup (write inv contexts n) h j = inv h j.
Proof.
  induction contexts as [|k tail IH]; cbn [write map lookup In]; [tauto|].
  intros H B. destruct (list_eq_dec _ h k) as [->|N].
  - rewrite (nth_indep _ _ (inv k 0)) by (rewrite length_map, length_seq; lia).
    rewrite map_nth, seq_nth; [reflexivity|lia].
  - apply IH; [intuition congruence|assumption].
Qed.

Definition descend (contexts : list history) (n : nat) :=
  flat_map (fun h => map (fun j => j::h) (seq 0 n)) contexts.
Lemma saved contexts n h j :
  In (j::h) (descend contexts n) <-> In h contexts /\ j < n.
Proof.
  unfold descend. rewrite in_flat_map. split.
  - intros [k [I H]]. apply in_map_iff in H. destruct H as [i [E B]].
    inversion E; subst. rewrite in_seq in B. split; [assumption|lia].
  - intros [I B]. exists h. split; [assumption|]. apply in_map_iff. exists j.
    rewrite in_seq. split; [reflexivity|lia].
Qed.

Fixpoint freeze (contexts : list history) (c : @code state (invariant fields)) : @code state block :=
  match c with
  | Call f => Call f
  | Sequence a b => Sequence (freeze contexts a) (freeze contexts b)
  | Branch g a b => Branch g (freeze contexts a) (freeze contexts b)
  | Loop n g inv body =>
      Loop n g (write inv contexts n) (freeze (descend contexts n) body)
  end.

Fixpoint load (c : @code state block) : @code state (@annotation state) :=
  match c with
  | Call f => Call f
  | Sequence a b => Sequence (load a) (load b)
  | Branch g a b => Branch g (load a) (load b)
  | Loop n g rows body => Loop n g (fun h j => interpret (lookup rows h j)) (load body)
  end.

Theorem preserves c : forall contexts,
  erase (load (freeze contexts c)) = erase (denote fields c).
Proof.
  induction c as [|a A b B|g a A b B|n g inv b B]; intro contexts;
    cbn [load freeze denote erase]; now rewrite ?A, ?B.
Qed.

Definition agrees (Q R : @post state) := forall k s, Q k s <-> R k s.
Definition equivalent (a b : @goals state) :=
  (obligations a <-> obligations b) /\ forall s, entry a s <-> entry b s.

Lemma split (g : @guard state) s (P Q R T : Prop) :
  (P <-> Q) -> (R <-> T) -> (split_guard g s P R <-> split_guard g s Q T).
Proof. unfold split_guard. destruct (g s) as [[]|]; tauto. Qed.

Local Lemma and_iff_compat (A B C D : Prop) :
  (A <-> C) -> (B <-> D) -> (A /\ B <-> C /\ D).
Proof. tauto. Qed.
Local Lemma forall_iff_compat {A : Type} (P Q : A -> Prop) :
  (forall x, P x <-> Q x) -> ((forall x, P x) <-> forall x, Q x).
Proof. firstorder. Qed.
Local Lemma impl_iff_compat_l (P Q R : Prop) : (Q <-> R) -> ((P -> Q) <-> (P -> R)).
Proof. tauto. Qed.
Local Lemma imp_iff_compat_l (P Q R : Prop) : (P -> (Q <-> R)) -> ((P -> Q) <-> (P -> R)).
Proof. tauto. Qed.

Theorem correspondence c : forall contexts h Q R,
  In h contexts -> agrees Q R ->
  equivalent (generate (load (freeze contexts c)) h Q)
             (generate (denote fields c) h R).
Proof.
  induction c as [f|a A b B|g a A b B|n g inv b B]; intros contexts h Q R I E;
    unfold equivalent; cbn [generate load freeze denote entry obligations].
  - unfold ready, agrees in *. firstorder.
  - destruct (B contexts h Q R I E) as [BO BE].
    specialize (A contexts h
      (follow (entry (generate (load (freeze contexts b)) h Q)) Q)
      (follow (entry (generate (denote fields b) h R)) R) I).
    assert (W : agrees (follow (entry (generate (load (freeze contexts b)) h Q)) Q)
                        (follow (entry (generate (denote fields b) h R)) R)).
    { intros [] t; cbn [follow]; try apply BE; apply E. }
    destruct (A W) as [AO AE]. tauto.
  - destruct (A contexts h Q R I E) as [AO AE].
    destruct (B contexts h Q R I E) as [BO BE].
    split; [tauto|]. intros s. apply split; auto.
  - split; [|intro s; rewrite cell; auto; reflexivity].
    apply and_iff_compat.
    + rewrite (cell _ _ _ _ _ I (Nat.le_0_l n)).
      apply forall_iff_compat. intro s. apply impl_iff_compat_l. apply split; [tauto|apply E].
    + apply forall_iff_compat. intro j. apply imp_iff_compat_l. intro L.
      rewrite (cell _ _ _ _ _ I L), (cell _ _ _ _ j I (Nat.lt_le_incl _ _ L)).
      assert (W : agrees (back (fun t => interpret (inv h j) t = true) Q)
                         (back (fun t => interpret (inv h j) t = true) R)).
      { intros [] t; cbn [back]; try reflexivity; apply E. }
      destruct (B (descend contexts n) (j::h) _ _ (proj2 (saved _ _ _ _) (conj I L)) W) as [BO BE].
      apply and_iff_compat; [exact BO|].
      apply forall_iff_compat. intro s. apply impl_iff_compat_l. apply split; [apply BE|apply E].
Qed.

Definition output c q := freeze [[]] (decorate fields c (fun _ => q)).
Theorem executable c q : erase (load (output c q)) = c.
Proof. unfold output. rewrite preserves. apply erases. Qed.

Theorem exact P c Q q (R : represents q Q) :
  derives P c Q <-> verifies P (load (output c q)) [] Q.
Proof.
  rewrite (Locals.complete fields P c Q q R).
  unfold output, verifies, entails.
  destruct (correspondence (decorate fields c (fun _ => q)) [[]] [] Q Q
    (or_introl eq_refl) (fun _ _ => iff_refl _)) as [A B].
  firstorder.
Qed.

Theorem snapshot pre after c supplied :
  review fields pre after c supplied = true <->
  supplied = Manifest.manifest pre after (stores fields) c /\
  (forall s, clauses pre s <> None) /\
  (forall s, clauses pre s = Some true ->
    verifies (fun t => t = s)
      (load (output c (Manifest.target after s))) [] (Manifest.promised after s)).
Proof.
  unfold review. rewrite (Manifest.exact _ _ _ _ (exhaustive fields)).
  unfold contract. split; intros [E [D A]]; refine (conj E (conj D _)).
  - intros s H. specialize (A s H).
    apply (proj1 (exact _ _ _ _ (Manifest.reflects after s))).
    apply (proj1 (relative _ _ _ _ (Manifest.reflects after s))). intros t ->. exact A.
  - intros s H. pose proof (proj2 (exact _ _ _ _ (Manifest.reflects after s)) (A s H)) as T.
    exact (sound _ _ _ T s eq_refl).
Qed.

End Syntax.
End Tables.
