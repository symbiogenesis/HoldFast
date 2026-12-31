(* SPDX-License-Identifier: Apache-2.0 *)
(* [Contract replay](../../PLAN.md#q25td). Regenerate the cases from the
   command, independently of the submitted list. A terminal case names
   both the entry snapshot and the actual exit, including propagation. *)
From Stdlib Require Import List Bool Lia PeanoNat.
Require Import source_contracts.
Import ListNotations Contracts.

Module Manifest.

Section Replay.
Context {S : Type}.

(* A public relation may permit multiple replies for one input. *)
Definition alternatives (domain : list S) :=
  flat_map (fun k => map (pair k) domain) [Next; Return; Error; Break; Continue].

Definition public (domain : list S) (permits : S -> exit -> S -> bool) : @summary S :=
  fun s => filter (fun kt => permits s (fst kt) (snd kt)) (alternatives domain).

Theorem replies domain (all : forall t : S, In t domain) permits s k t :
  In (k,t) (public domain permits s) <-> permits s k t = true.
Proof.
  unfold public. rewrite filter_In. cbn [fst snd]. split; [tauto|].
  intro P. split; [|assumption]. apply in_flat_map. exists k; split.
  - destruct k; cbn; tauto.
  - apply in_map, all.
Qed.

Theorem opaque domain (all : forall t : S, In t domain) permits s Q :
  safe (run (Call (public domain permits)) s) Q <->
  (exists k t, permits s k t = true) /\ (forall k t, permits s k t = true -> Q k t).
Proof.
  cbn [run]. rewrite safe_call. unfold ready. split.
  - intros [N A]. split.
    + destruct (public domain permits s) as [|[k t] rest] eqn:E; [contradiction|].
      exists k,t. apply (replies domain all). rewrite E. now left.
    + intros k t P. apply A, (replies domain all), P.
  - intros [[k [t H]] Qs]. split.
    + apply (replies domain all) in H. intro E. now rewrite E in H.
    + intros j u H'. apply Qs, (replies domain all), H'.
Qed.

(* Independent expansion of back edges. Break returns to the enclosing
   sequence. Only fallthrough and continue repeat the body. *)
Definition resume (again : S -> @outcomes S) (o : @reply S) : @outcomes S :=
  match o with
  | None => [None]
  | Some (Next,t) | Some (Continue,t) => again t
  | Some (Break,t) => [Some (Next,t)]
  | Some (k,t) => [Some (k,t)]
  end.

Fixpoint expand (c : @code S unit) : S -> @outcomes S :=
  match c with
  | Call f => invoke f
  | Sequence a b => fun s => flat_map (fun o =>
      match o with Some (Next,t) => expand b t | _ => [o] end) (expand a s)
  | Branch g a b => fun s =>
      match g s with Some true => expand a s | Some false => expand b s | None => [None] end
  | Loop n g _ b =>
      (fix visit m s :=
        match g s with
        | None => [None]
        | Some false => [Some (Next,s)]
        | Some true =>
            match m with
            | 0 => [None]
            | Datatypes.S k => flat_map (resume (visit k)) (expand b s)
            end
        end) n
  end.

Lemma flat_same (xs : @outcomes S) (f h : @reply S -> @outcomes S) :
  (forall o, f o = h o) -> flat_map f xs = flat_map h xs.
Proof. intro E. induction xs; cbn; [reflexivity|now rewrite E, IHxs]. Qed.

Theorem expansion c : forall s, expand c s = run c s.
Proof.
  induction c as [f|a A b B|g a A b B|n g [] b B]; intro s; cbn [expand run].
  - reflexivity.
  - rewrite A. apply flat_same. intros [[[] t]|]; try reflexivity. apply B.
  - unfold select. destruct (g s) as [[]|]; auto.
  - revert s. induction n as [|n IH]; intro s; cbn [iterate]; unfold select at 1;
      destruct (g s) as [[]|]; try reflexivity.
    rewrite B. apply flat_same. intros [[[] t]|]; try reflexivity; apply IH.
Qed.

Definition truth (b : option bool) := match b with Some true => true | _ => false end.
Lemma truth_spec b : truth b = true <-> b = Some true.
Proof. destruct b as [[]|]; cbn; intuition discriminate. Qed.

Context (pre : list (@guard S)).
Context (after : S -> exit -> list (@guard S)).

Definition promised s k t := clauses (after s k) t = Some true.
Definition target s k t := truth (clauses (after s k) t).
Lemma reflects s : represents (target s) (promised s).
Proof. intros k t. apply truth_spec. Qed.

Inductive observation :=
| Skipped (old : S) (defined : bool)
| Stopped (old : S) (out : @reply S) (passed : bool).

Definition passes o :=
  match o with Skipped _ b | Stopped _ _ b => b end.

Definition events c s : list observation :=
  match clauses pre s with
  | None => [Skipped s false]
  | Some false => [Skipped s true]
  | Some true => map (fun o => Stopped s o (accepts (target s) o)) (expand c s)
  end.

Lemma per_entry c s :
  forallb passes (events c s) = true <->
  clauses pre s <> None /\ (clauses pre s = Some true -> safe (run c s) (promised s)).
Proof.
  unfold events. rewrite expansion. destruct (clauses pre s) as [[]|]; cbn [forallb passes];
    try (intuition discriminate).
  assert (E : forall xs, forallb passes (map (fun o => Stopped s o (accepts (target s) o)) xs) =
                         forallb (accepts (target s)) xs).
  { induction xs; cbn; [reflexivity|now rewrite IHxs]. }
  rewrite E. fold (wp (run c) (target s) s).
  rewrite (wp_exact _ _ _ (reflects s)). intuition discriminate.
Qed.

Definition manifest domain c := flat_map (events c) domain.
Theorem all_exits domain (all : forall s, In s domain) c :
  forallb passes (manifest domain c) = true <-> contract pre after c.
Proof.
  unfold manifest, contract. assert (E : forallb passes (flat_map (events c) domain) = true <->
    forall s, forallb passes (events c s) = true).
  { split; intro H.
    - intros s. rewrite forallb_forall in *. intros o I. apply H, in_flat_map. exists s; auto.
    - rewrite forallb_forall. intros o I. apply in_flat_map in I.
      destruct I as [s [_ I]]. now apply (proj1 (forallb_forall _ _) (H s)). }
  rewrite E. setoid_rewrite per_entry. unfold promised. firstorder.
Qed.

Context (same : forall x y : S, {x = y} + {x <> y}).
Definition equal (x y : observation) : {x = y} + {x <> y}.
Proof. repeat decide equality; apply same. Defined.

Definition replay domain c supplied :=
  if list_eq_dec equal supplied (manifest domain c) then forallb passes supplied else false.

Theorem exact domain (all : forall s, In s domain) c supplied :
  replay domain c supplied = true <->
  supplied = manifest domain c /\ contract pre after c.
Proof.
  unfold replay. destruct (list_eq_dec _ _ _) as [->|N].
  - rewrite (all_exits domain all). tauto.
  - intuition discriminate.
Qed.

Corollary missing domain c left right o :
  manifest domain c = left ++ o :: right ->
  replay domain c (left ++ right) = false.
Proof.
  intro E. unfold replay. destruct (list_eq_dec _ _ _) as [H|]; [|reflexivity].
  rewrite E in H. apply (f_equal (@length _)) in H. rewrite !length_app in H. cbn in H. lia.
Qed.

(* Generate a separate annotation family for each allowed snapshot. *)
Definition certified compile c :=
  (forall s, clauses pre s <> None) /\
  forall s, clauses pre s = Some true ->
    verifies (fun t => t = s) (annotate compile c (fun _ => target s)) [] (promised s).

Theorem coverage compile (sound : faithful compile) c :
  contract pre after c <-> certified compile c.
Proof.
  unfold contract, certified. split; intros [D A]; split; try assumption.
  - intros s H. apply (complete compile sound _ c _ _ (reflects s)).
    intros t ->. now apply A.
  - intros s H. exact (proj2 (complete compile sound (fun t => t = s) c _ _ (reflects s)) (A s H) s eq_refl).
Qed.

Theorem sufficient domain (all : forall s, In s domain) compile (F : faithful compile)
    c supplied budget :
  length domain <= budget ->
  let run_check := fun fuel => if length domain <=? fuel then Some (replay domain c supplied) else None in
  exists b, run_check budget = Some b /\
    (b = true <-> supplied = manifest domain c /\ certified compile c) /\
    forall more, budget <= more -> run_check more = Some b.
Proof.
  intros E check. exists (replay domain c supplied). unfold check.
  rewrite (proj2 (Nat.leb_le _ _) E).
  split; [reflexivity|]. split.
  - rewrite (exact domain all), (coverage compile F). tauto.
  - intros more H. rewrite (proj2 (Nat.leb_le _ _) (Nat.le_trans _ _ _ E H)). reflexivity.
Qed.

End Replay.
End Manifest.
