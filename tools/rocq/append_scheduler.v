(* SPDX-License-Identifier: Apache-2.0 *)
(* [Durable scheduling](../../docs/language/application-profile.md#recovery-between-processes).
   One writer reserves before sending. A lost reply leaves the reservation
   intact even when the worker transaction committed. Each key has one body. *)

From Stdlib Require Import Lists.List Arith.PeanoNat.
Require Import append_ledger.
Import ListNotations Ledger.

Module Queue.

Inductive phase := Ready | Probe | Blocked | Evidence (n : nat) | Done (n : nat).
Inductive cut := Before | Lost | Saved.
Inductive action :=
| Visit (k worker : nat) (at_cut : cut)
| Supply (k n : nat)
| Advance (time : nat)
| Replace (id : nat) (refuse : bool).

Record state := pair { worker : store; jobs : nat -> phase }.
Definition start := pair initial (fun _ => Ready).
Definition change q k p s := pair s (fun x => if x =? k then p else jobs q x).
Definition reserve p := match p with Ready => Probe | _ => p end.
Definition request p :=
  match p with
  | Ready => Some Append | Probe => Some Query | Evidence n => Some (Reconcile n)
  | _ => None
  end.
Definition record p a :=
  match identity a with
  | Some n => Done n
  | None =>
    match a with
    | Expired | WrongEvidence => Blocked
    | Unknown => match p with Probe => Ready | _ => reserve p end
    | _ => reserve p
    end
  end.

Section Service.
Context (payload : nat -> nat).

Definition visit q k g c :=
  let s := worker q in
  let p := jobs q k in
  match request p with
  | None => q
  | Some op =>
    let result := deliver s g k (payload k) op in
    match c with
    | Before => change q k (reserve p) s
    | Lost => change q k (reserve p) (snd result)
    | Saved => change q k (record p (fst result)) (snd result)
    end
  end.

Definition step q a :=
  match a with
  | Visit k g c => visit q k g c
  | Supply k n =>
    match jobs q k with Blocked => change q k (Evidence n) (worker q) | _ => q end
  | Advance t => pair (snd (apply_command (worker q) (Tick t))) (jobs q)
  | Replace id b => pair (snd (apply_command (worker q) (Upgrade id b))) (jobs q)
  end.

Fixpoint run q actions :=
  match actions with [] => q | a :: rest => run (step q a) rest end.

Definition agrees k (r : option entry) p :=
  match r with
  | None => match p with Ready | Probe => True | _ => False end
  | Some e => body e = payload k /\
              match p with Ready => False | Done n => event e = n | _ => True end
  end.
Definition valid q :=
  unique (worker q) /\ used (worker q) = [] /\
  forall k, agrees k (lookup k (worker q)) (jobs q k).

Lemma update q k p s : valid q -> unique s -> used s = [] ->
  (forall j, j <> k -> lookup j s = lookup j (worker q)) ->
  agrees k (lookup k s) p -> valid (change q k p s).
Proof.
  intros [_ [_ all]] keys unused frame focus.
  split; [exact keys|]. split; [exact unused|].
  intro j. cbn [change jobs worker].
  destruct (j =? k) eqn:test.
  - apply Nat.eqb_eq in test. now subst j.
  - apply Nat.eqb_neq in test. rewrite frame by assumption. apply all.
Qed.

Lemma mark q k p : valid q ->
  agrees k (lookup k (worker q)) p -> valid (change q k p (worker q)).
Proof.
  intros ok focus. destruct ok as [u [unused all]]. apply update; auto.
  split; [assumption|]. auto.
Qed.

Lemma inserted q k p : valid q -> lookup k (worker q) = None ->
  agrees k (Some (fresh k (payload k) (worker q))) p ->
  valid (change q k p (insert k (payload k) (worker q))).
Proof.
  intros ok none focus. apply update; [exact ok| | | |].
  - apply (proj1 (extend _ _ _ (proj1 ok) none)).
  - exact (proj1 (proj2 ok)).
  - intros j different. unfold lookup. cbn [insert effects find fresh key].
    rewrite (proj2 (Nat.eqb_neq k j)) by auto. reflexivity.
  - unfold lookup. cbn [insert effects find fresh key]. rewrite Nat.eqb_refl. exact focus.
Qed.

Theorem visit_valid q k g c : valid q -> valid (visit q k g c).
Proof.
  intro ok. pose proof (proj2 (proj2 ok) k) as focus.
  unfold visit. destruct (jobs q k) as [| | |n|n] eqn:job; try exact ok.
  - destruct (lookup k (worker q)) as [r|] eqn:hit; [destruct focus as [_ f]; contradiction|].
    cbn [request]. unfold deliver. rewrite hit.
    destruct (g =? generation (worker q)), c; cbn [fst snd reserve record identity];
      first [apply mark; [exact ok|rewrite hit; exact I] |
             apply inserted; [exact ok|exact hit|cbn; auto]].
  - cbn [request]. unfold deliver.
    destruct (g =? generation (worker q)).
    + destruct (lookup k (worker q)) as [r|] eqn:hit.
      * destruct focus as [body_ok _]. rewrite body_ok, Nat.eqb_refl.
        destruct (created r + 2 <=? clock (worker q)), c;
          (apply mark; [exact ok|rewrite hit; cbn; auto]).
      * destruct c; (apply mark; [exact ok|rewrite hit; exact I]).
    + destruct c; (apply mark; [exact ok|exact focus]).
  - cbn [request]. unfold deliver.
    destruct (lookup k (worker q)) as [r|] eqn:hit; [|contradiction].
    destruct focus as [body_ok _]. rewrite body_ok, Nat.eqb_refl.
    destruct (event r =? n) eqn:same_id.
    + apply Nat.eqb_eq in same_id.
      destruct (g =? generation (worker q)), c; (apply mark; [exact ok|rewrite hit; cbn; auto]).
    + destruct (g =? generation (worker q)), c; (apply mark; [exact ok|rewrite hit; cbn; auto]).
Qed.

Lemma step_valid q a : valid q -> valid (step q a).
Proof.
  intros ok. destruct a as [k g c|k n|time|id refuse].
  - apply visit_valid. exact ok.
  - pose proof (proj2 (proj2 ok) k) as focus.
    cbn [step]. destruct (jobs q k); try exact ok.
    apply mark; [exact ok|]. destruct (lookup k (worker q)); exact focus.
  - cbn [step apply_command]. destruct (clock (worker q) <=? time); exact ok.
  - cbn [step apply_command]. destruct (migration (worker q)) as [old|].
    + destruct (old =? id); exact ok.
    + destruct refuse; exact ok.
Qed.

Theorem histories actions : valid (run start actions).
Proof.
  assert (init : valid start) by (split; [split; constructor|split; [reflexivity|intro; exact I]]).
  revert init. generalize start. induction actions as [|a rest ih]; intros q ok.
  - exact ok.
  - apply ih. apply step_valid. exact ok.
Qed.

Theorem no_retry actions :
  NoDup (map key (effects (worker (run start actions)))) /\ used (worker (run start actions)) = [].
Proof. destruct (histories actions) as [[keys _] [unused _]]. auto. Qed.

Theorem result actions k n : jobs (run start actions) k = Done n ->
  exists r, lookup k (worker (run start actions)) = Some r /\ body r = payload k /\ event r = n.
Proof.
  intro done. pose proof (proj2 (proj2 (histories actions)) k) as focus.
  rewrite done in focus. destruct (lookup k (worker (run start actions))) as [r|]; [|contradiction].
  exists r. auto.
Qed.

Lemma done_step q k n a : jobs q k = Done n -> jobs (step q a) k = Done n.
Proof.
  intro done. destruct a as [j g c|j e|t|id b]; try exact done.
  - cbn [step]. unfold visit. destruct (Nat.eq_dec k j) as [same|different].
    + subst j. rewrite done. exact done.
    + destruct (request (jobs q j)); [|exact done]. destruct c;
        cbn [change jobs]; rewrite (proj2 (Nat.eqb_neq k j) different); exact done.
  - cbn [step]. destruct (Nat.eq_dec k j) as [same|different].
    + subst j. rewrite done. exact done.
    + destruct (jobs q j); try exact done. cbn [change jobs].
      rewrite (proj2 (Nat.eqb_neq k j) different). exact done.
Qed.

Theorem durable q k n actions : jobs q k = Done n -> jobs (run q actions) k = Done n.
Proof.
  revert q. induction actions as [|a rest ih]; intros q done.
  - exact done.
  - apply ih, done_step. exact done.
Qed.

Definition serve q k := visit q k (generation (worker q)) Saved.

Lemma present q k r : valid q -> lookup k (worker q) = Some r ->
  worker (serve q k) = worker q /\
  (jobs (serve q k) k = Done (event r) \/ jobs (serve q k) k = Blocked).
Proof.
  intros ok hit. pose proof (proj2 (proj2 ok) k) as focus.
  rewrite hit in focus. destruct focus as [body_ok state_ok].
  unfold serve, visit. destruct (jobs q k) as [| | |n|n] eqn:job; [contradiction| | | |].
  - cbn [request]. unfold deliver. rewrite Nat.eqb_refl, hit, body_ok, Nat.eqb_refl.
    destruct (created r + 2 <=? clock (worker q)); cbn [change jobs worker];
      rewrite Nat.eqb_refl; auto.
  - cbn [request]. auto.
  - cbn [request]. unfold deliver. rewrite Nat.eqb_refl, hit, body_ok, Nat.eqb_refl.
    destruct (event r =? n) eqn:test; cbn [change jobs worker]; rewrite Nat.eqb_refl.
    + apply Nat.eqb_eq in test. rewrite test. auto.
    + auto.
  - cbn [request]. rewrite state_ok. auto.
Qed.

(* After the link heals, two reliable visits suffice. Supply an independently
   reconciled event between visits if the first finds an expired operation. *)
Definition recover q k n := serve (step (serve q k) (Supply k n)) k.

Theorem committed q k r : valid q -> lookup k (worker q) = Some r ->
  jobs (recover q k (event r)) k = Done (event r).
Proof.
  intros ok hit. destruct (present q k r ok hit) as [unchanged [done|blocked]].
  - apply done_step with (a := Visit k (generation (worker (step (serve q k) (Supply k (event r))))) Saved).
    apply done_step. exact done.
  - pose proof (proj2 (proj2 ok) k) as focus. rewrite hit in focus. destruct focus as [body_ok _].
    unfold recover. cbn [step]. rewrite blocked. set (u := serve q k) in *. unfold serve, visit.
    cbn [jobs worker change]. rewrite Nat.eqb_refl. cbn [request].
    unfold deliver. rewrite Nat.eqb_refl, unchanged, hit, body_ok, !Nat.eqb_refl.
    cbn [change jobs]. rewrite Nat.eqb_refl. reflexivity.
Qed.

Theorem missing q k n : valid q -> lookup k (worker q) = None ->
  jobs (recover q k n) k = Done (S (length (effects (worker q)))).
Proof.
  intros ok miss. pose proof (proj2 (proj2 ok) k) as focus. rewrite miss in focus.
  unfold recover, serve, visit. destruct (jobs q k); try contradiction.
  - cbn [request]. unfold deliver. rewrite Nat.eqb_refl, miss.
    cbn [step jobs worker change record fst snd identity]. rewrite Nat.eqb_refl.
    cbn [request jobs worker change]. rewrite Nat.eqb_refl. cbn [request jobs change].
    rewrite Nat.eqb_refl. reflexivity.
  - cbn [request]. unfold deliver. rewrite Nat.eqb_refl, miss.
    cbn [step jobs worker change record fst snd identity].
    rewrite Nat.eqb_refl. cbn [request jobs worker change]. rewrite Nat.eqb_refl.
    cbn [request]. rewrite Nat.eqb_refl, miss.
    cbn [jobs change]. rewrite Nat.eqb_refl. reflexivity.
Qed.

End Service.
End Queue.
