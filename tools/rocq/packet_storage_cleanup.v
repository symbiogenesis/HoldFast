(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
Require Import packet_steps packet_storage_reader packet_scratch.
Import ListNotations.

(* A suspension retains the complete packed state. Only exhaustion allows
   another quantum. A failed fetch, refusal or halt ends the schedule. *)
Module PacketStorageCleanup.
Import PacketSteps PacketStorageReader.

Definition append rows (result : list Sample * R.Exit * S.State) :=
  let '(more,why,last) := result in (rows ++ more,why,last).

Definition resume result next :=
  match result with
  | (rows,R.Exhausted,p) => append rows (next p)
  | _ => result
  end.

Fixpoint slices text quanta p :=
  match quanta with
  | [] => R.replay text 0 p
  | n :: rest => resume (R.replay text n p) (slices text rest)
  end.

Lemma split text n m p :
  R.replay text (n+m) p = resume (R.replay text n p) (R.replay text m).
Proof.
  unfold R.replay. revert p. induction n as [|n ih]; intro p; cbn [Nat.add R.run];
    destruct (S.halted p) eqn:done.
  - destruct m; cbn [R.run]; now rewrite done.
  - cbn [resume]. now destruct (R.run _ _ _ _ m p) as [[rows why] last].
  - reflexivity.
  - destruct (fetch text (S.address p)) as [w|]; [|reflexivity].
    destruct (S.step p w) as [[es q]|]; [|reflexivity].
    rewrite ih. destruct (R.run _ _ _ _ n q) as [[rows why] last].
    destruct why; try reflexivity. cbn [resume].
    now destruct (R.run _ _ _ _ m last) as [[more reason] final].
Qed.

Theorem interruptions text quanta p :
  slices text quanta p = R.replay text (list_sum quanta) p.
Proof.
  revert p. induction quanta as [|n rest ih]; intro p; [reflexivity|].
  cbn [slices]. change (list_sum (n :: rest)) with (n + list_sum rest). rewrite split.
  destruct (R.replay _ _ _) as [[rows why] next]. destruct why; try reflexivity.
  cbn [resume]. now rewrite ih.
Qed.

Lemma length_bound text n p rows why last :
  R.replay text n p = (rows,why,last) -> length rows <= n /\
    (why = R.Exhausted -> length rows = n).
Proof.
  unfold R.replay. revert p rows why last.
  induction n as [|n ih]; intros p rows why last; cbn [R.run]; destruct (S.halted p).
  1-3: injection 1 as <- <- <-; cbn; split; [lia|intros; congruence].
  destruct (fetch text (S.address p)) as [w|]; [|injection 1 as <- <- <-; split; [cbn; lia|discriminate]].
  destruct (S.step p w) as [[es q]|]; [|injection 1 as <- <- <-; split; [cbn; lia|discriminate]].
  destruct (R.run _ _ _ _ n q) as [[more reason] final] eqn:later.
  injection 1 as <- <- <-. destruct (ih _ _ _ _ later) as [bound exact_count].
  cbn [length]. split; [lia|intro exhausted; now rewrite (exact_count exhausted)].
Qed.

(* While the private switcher owns a suspended close the loan remains
   live, even when the remaining register happens to contain zero. *)
Definition publish quanta p :=
  let '(rows,why,q) := slices W.wipe quanta (gate p) in
  match why with
  | R.Exhausted => if length rows =? 31 then Some q else None
  | _ => None
  end.

Lemma incomplete quanta p : list_sum quanta < 31 -> publish quanta p = None.
Proof.
  intro short. unfold publish. rewrite interruptions.
  destruct (R.replay _ _ _) as [[rows why] q] eqn:ran. destruct why; try reflexivity.
  pose proof (proj1 (length_bound _ _ _ _ _ _ ran)).
  now rewrite (proj2 (Nat.eqb_neq (length rows) 31) ltac:(lia)).
Qed.

Definition clean p q := preserved p q /\
  (forall r, (r < 32)%N -> S.registers q r = Some (false,0%N)) /\
  S.links q = [].

Local Opaque R.replay.

Lemma running_wipe s :
  match W.clear W.wipe s with Some (_,u) => stopped u = false | _ => False end.
Proof. vm_compute. reflexivity. Qed.

Local Opaque W.clear.

Theorem completed p s : S.Represents p s ->
  exists rows q t, W.clear W.wipe s = Some (rows,t) /\
    length rows = 31 /\ S.Represents q t /\ clean p q /\
    forall quanta, list_sum quanta = 31 ->
      slices W.wipe quanta (gate p) = (rows,R.Exhausted,q) /\ publish quanta p = Some q.
Proof.
  intro rep.
  destruct (W.verify _ _ (W.erased s)) as (rows & t & clear & path & _ & size & _ & zero & mem & _ & links & _).
  destruct (K.lift _ _ _ _ _ (closing _ _ rep) path) as [q [ran same]].
  pose proof (wipe_readonly s) as quiet. rewrite clear in quiet.
  assert (running : S.halted q = false).
  { rewrite (S.at_halt _ _ same).
    pose proof (running_wipe s) as live.
    now rewrite clear in live. }
  exists rows,q,t. split; [exact clear|]. split; [exact size|]. split; [exact same|]. split.
  - split.
    + split; [now rewrite (S.at_memory _ _ same), mem, (S.at_memory _ _ rep)|].
      exact (K.marks _ _ _ _ ran quiet).
    + split; [|now rewrite (S.at_stack _ _ same)].
      intros r inside. apply R.raw_scalar.
      exact (eq_trans (S.at_register _ _ same r) (zero _ inside)).
  - intros quanta budget. unfold K.segment in ran. rewrite size, running in ran.
    unfold publish. rewrite interruptions, budget, ran, size. now split.
Qed.

(* At every cut, including a cut after the penultimate instruction,
   resumption from the retained bank must retire exactly the suffix. *)
Theorem continuation quanta later p :
  list_sum quanta + list_sum later = 31 ->
  exists rows q prefix paused suffix,
    slices W.wipe quanta (gate p) = (prefix,R.Exhausted,paused) /\
    length prefix = list_sum quanta /\
    slices W.wipe later paused = (suffix,R.Exhausted,q) /\
    rows = prefix ++ suffix /\ length rows = 31 /\ clean p q /\
    publish (quanta ++ later) p = Some q.
Proof.
  intro budget. assert (rep : S.Represents p (S.expand p)) by (constructor; reflexivity).
  destruct (completed _ _ rep) as (rows & q & t & _ & size & _ & clean_bank & all).
  destruct (all (quanta ++ later) ltac:(now rewrite list_sum_app)) as [ran safe].
  rewrite interruptions, list_sum_app, split in ran. rewrite !interruptions.
  destruct (R.replay W.wipe (list_sum quanta) (gate p)) as [[pre why] paused] eqn:cut.
  destruct why; try discriminate. cbn [resume] in ran.
  destruct (R.replay W.wipe (list_sum later) paused) as [[post reason] final] eqn:rest.
  injection ran as <- -> ->. exists (pre ++ post),q,pre,paused,post.
  split; [reflexivity|]. split; [exact (proj2 (length_bound _ _ _ _ _ _ cut) eq_refl)|].
  split; [now rewrite interruptions|]. split; [reflexivity|]. now split; [|split].
Qed.

End PacketStorageCleanup.
