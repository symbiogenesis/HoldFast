(* SPDX-License-Identifier: Apache-2.0 *)
(* [Recovery and consuming migration](../../docs/language/application-profile.md#testing-recovery-across-providers).
   Commands are serialized at durable commit. Keys, contents and migration
   identities are indices in an injective dictionary for the recording. *)

From Stdlib Require Import Lists.List Arith.PeanoNat.
Import ListNotations.

Module Ledger.

Inductive mode := Append | Query | Reconcile (evidence : nat).
Inductive command :=
| Deliver (worker key body : nat) (operation : mode)
| Tick (time : nat)
| Upgrade (name : nat) (refuse : bool).

Inductive answer :=
| Committed (event : nat) | Replayed (event : nat) | Found (event : nat)
| Reconciled (event : nat) | Conflict | Unknown | Stale | WrongEvidence
| Exhausted | Expired | Advanced | Rollback
| Migrated | Refused | Recovered | DifferentMigration.

Record entry := row { key : nat; body : nat; event : nat; created : nat; origin : nat }.
Record store := db {
  clock : nat;
  migration : option nat;
  effects : list entry;
  used : list nat
}.

Definition initial := db 0 None [] [].
Definition generation s := match migration s with None => 1 | Some _ => 2 end.
Definition lookup k s := find (fun r => key r =? k) (effects s).
Definition fresh k v s := row k v (S (length (effects s))) (clock s) (generation s).
Definition insert k v s :=
  db (clock s) (migration s) (fresh k v s :: effects s) (used s).
Definition spend k s := db (clock s) (migration s) (effects s) (k :: used s).

Definition deliver (s : store) worker k v op : answer * store :=
  if worker =? generation s then
    match lookup k s with
    | None =>
        match op with
        | Append => (Committed (event (fresh k v s)), insert k v s)
        | _ => (Unknown, s)
        end
    | Some r =>
        if body r =? v then
          match op with
          | Reconcile n => if event r =? n then (Reconciled n, s) else (WrongEvidence, s)
          | _ =>
              if created r + 2 <=? clock s then (Expired, s)
              else match op with
                   | Query => (Found (event r), s)
                   | _ => if in_dec Nat.eq_dec k (used s) then (Exhausted, s)
                          else (Replayed (event r), spend k s)
                   end
          end
        else (Conflict, s)
    end
  else (Stale, s).

Definition apply_command (s : store) (c : command) : answer * store :=
  match c with
  | Deliver g k v op => deliver s g k v op
  | Tick n => if clock s <=? n then (Advanced, db n (migration s) (effects s) (used s))
              else (Rollback, s)
  | Upgrade name refuse =>
      match migration s with
      | None => if refuse then (Refused, s)
                else (Migrated, db (clock s) (Some name) (effects s) (used s))
      | Some prior => if prior =? name then (Recovered, s) else (DifferentMigration, s)
      end
  end.

Fixpoint run s (calls : list command) : store :=
  match calls with
  | [] => s
  | c :: rest => run (snd (apply_command s c)) rest
  end.

Definition unique s := NoDup (map key (effects s)) /\ NoDup (used s).
Definition persists s t :=
  clock s <= clock t /\ incl (effects s) (effects t) /\ incl (used s) (used t) /\
  (forall id, migration s = Some id -> migration t = Some id).

Lemma absent s k : lookup k s = None -> ~ In k (map key (effects s)).
Proof.
  unfold lookup. induction (effects s) as [|r rest ih]; cbn; [auto|].
  destruct (key r =? k) eqn:e; [discriminate|].
  apply Nat.eqb_neq in e. intros none [hit|hit]; [contradiction|exact (ih none hit)].
Qed.

Lemma same s : persists s s.
Proof. unfold persists. repeat split; auto using Nat.le_refl, incl_refl. Qed.

Lemma extend s k v : unique s -> lookup k s = None ->
  unique (insert k v s) /\ persists s (insert k v s).
Proof.
  intros [keys retries] none. unfold unique, persists, insert. cbn.
  repeat split; auto using Nat.le_refl, incl_refl, incl_tl.
  constructor; [apply absent|]; assumption.
Qed.

Lemma charge s k : unique s -> ~ In k (used s) ->
  unique (spend k s) /\ persists s (spend k s).
Proof.
  intros [keys retries] free. unfold unique, persists, spend. cbn.
  repeat split; auto using Nat.le_refl, incl_refl, incl_tl. constructor; assumption.
Qed.

Lemma step s c : unique s ->
  unique (snd (apply_command s c)) /\ persists s (snd (apply_command s c)).
Proof.
  intro ok. destruct c as [g k v op | n | id refuse]; cbn [apply_command].
  - unfold deliver. destruct (g =? generation s); [|auto using same].
    destruct (lookup k s) as [r|] eqn:found.
    + destruct (body r =? v); [|auto using same].
      destruct op as [| |n].
      * destruct (created r + 2 <=? clock s); [auto using same|].
        destruct (in_dec Nat.eq_dec k (used s)); [auto using same|apply charge; assumption].
      * destruct (created r + 2 <=? clock s); auto using same.
      * destruct (event r =? n); auto using same.
    + destruct op; [apply extend; assumption|auto using same|auto using same].
  - destruct (clock s <=? n) eqn:le; [|auto using same].
    apply Nat.leb_le in le. split; [exact ok|].
    unfold persists. cbn. repeat split; auto using incl_refl.
  - destruct (migration s) as [prior|] eqn:old.
    + destruct (prior =? id); auto using same.
    + destruct refuse; [auto using same|]. split; [exact ok|].
      unfold persists. cbn. repeat split; auto using incl_refl, Nat.le_refl.
      rewrite old. discriminate.
Qed.

Theorem histories calls s : unique s -> unique (run s calls) /\ persists s (run s calls).
Proof.
  revert s. induction calls as [|c rest ih]; intros s ok; [split; [exact ok|apply same]|].
  destruct (step s c ok) as [next [time [rows [uses m]]]].
  destruct (ih _ next) as [out [time' [rows' [uses' m']]]].
  split; [exact out|]. unfold persists. cbn.
  repeat split; eauto using Nat.le_trans, incl_tran.
Qed.

Theorem once calls :
  NoDup (map key (effects (run initial calls))) /\ NoDup (used (run initial calls)).
Proof.
  assert (init : unique initial) by (split; constructor). exact (proj1 (histories calls initial init)).
Qed.

Theorem expired s k r :
  lookup k s = Some r -> created r + 2 <= clock s ->
  deliver s (generation s) k (body r) Append = (Expired, s) /\
  deliver s (generation s) k (body r) Query = (Expired, s) /\
  (forall n, deliver s (generation s) k (body r) (Reconcile n) = (Reconciled n, s) <-> event r = n).
Proof.
  intros found past. apply Nat.leb_le in past.
  unfold deliver. rewrite Nat.eqb_refl, found, Nat.eqb_refl, past.
  split; [reflexivity|]. split; [reflexivity|]. intro n.
  destruct (event r =? n) eqn:test; [apply Nat.eqb_eq in test|apply Nat.eqb_neq in test].
  - intuition.
  - split; [discriminate|contradiction].
Qed.

Theorem retired s id calls : unique s -> migration s = Some id ->
  let t := run s calls in
  apply_command t (Upgrade id false) = (Recovered, t) /\
  forall k v op, deliver t 1 k v op = (Stale, t).
Proof.
  intros ok owner. destruct (histories calls s ok) as [_ [_ [_ [_ preserved]]]].
  cbn zeta. unfold apply_command, deliver, generation. rewrite (preserved id owner), Nat.eqb_refl.
  split; reflexivity.
Qed.

Definition identity a :=
  match a with
  | Committed n | Replayed n | Found n | Reconciled n => Some n
  | _ => None
  end.

Theorem receipt s g k v op n :
  identity (fst (deliver s g k v op)) = Some n ->
  exists r, In r (effects (snd (deliver s g k v op))) /\
    key r = k /\ body r = v /\ event r = n.
Proof.
  unfold deliver. destruct (g =? generation s); [|discriminate].
  destruct (lookup k s) as [r|] eqn:found.
  - unfold lookup in found. apply find_some in found as [member eq].
    apply Nat.eqb_eq in eq. destruct (body r =? v) eqn:value; [|discriminate].
    apply Nat.eqb_eq in value.
    destruct op as [| |e].
    + destruct (created r + 2 <=? clock s); [discriminate|].
      destruct (in_dec Nat.eq_dec k (used s)); [discriminate|].
      intro hit. inversion hit. exists r. auto.
    + destruct (created r + 2 <=? clock s); [discriminate|].
      intro hit. inversion hit. exists r. auto.
    + destruct (event r =? e) eqn:number; [|discriminate].
      apply Nat.eqb_eq in number. cbn. intro hit. injection hit as eqn. subst n.
      exists r. repeat split; assumption.
  - destruct op; try discriminate. intro hit. inversion hit.
    exists (fresh k v s). cbn. auto.
Qed.

Lemma retained t r :
  NoDup (map key (effects t)) -> In r (effects t) -> lookup (key r) t = Some r.
Proof.
  unfold lookup. induction (effects t) as [|a rest ih]; [contradiction|].
  intros keys [here|later]; cbn.
  - subst. rewrite Nat.eqb_refl. reflexivity.
  - inversion keys as [|? ? absent_key others]; subst.
    destruct (key a =? key r) eqn:same_key; [|auto].
    apply Nat.eqb_eq in same_key. exfalso. apply absent_key.
    rewrite same_key. apply in_map. exact later.
Qed.

Theorem recovery s g k v op n calls : unique s ->
  identity (fst (deliver s g k v op)) = Some n ->
  let t := run (snd (deliver s g k v op)) calls in
  deliver t (generation t) k v (Reconcile n) = (Reconciled n, t).
Proof.
  intros ok issued t. destruct (receipt _ _ _ _ _ _ issued) as [r [member [k' [v' n']]]].
  pose proof (proj1 (step s (Deliver g k v op) ok)) as next.
  destruct (histories calls _ next) as [[keys _] [_ [keep _]]].
  assert (lookup k t = Some r) as hit.
  { rewrite <- k'. apply retained; [exact keys|apply keep; exact member]. }
  unfold deliver. rewrite Nat.eqb_refl, hit, v', n', !Nat.eqb_refl. reflexivity.
Qed.

Definition snapshot s :=
  (clock s, migration s, map (fun r => (r, if in_dec Nat.eq_dec (key r) (used s) then true else false)) (effects s)).

Fixpoint observe s (calls : list command) :=
  match calls with
  | [] => []
  | c :: rest =>
      let '(result, t) := apply_command s c in
      (result, snapshot t) :: observe t rest
  end.

End Ledger.
