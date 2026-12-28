(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import bounded_pool pool_links.
Import ListNotations BoundedPool PoolLinks.

Module PoolLifetime.

(* Within one exclusive identity sequence, replacing the backing consumes
   an identity even when the new capacity or every stored byte is identical. *)
Definition idle s :=
  match s with
  | SlotFree _ => true
  | SlotLive _ _ r _ | SlotQuarantined _ r => r =? 0
  end.

Definition reset (p : Pool) (capacity : nat) :=
  match p_refs p with
  | [] => if (p_id p <? 255) && forallb idle (p_slots p)
          then Some (init_pool (S (p_id p)) capacity) else None
  | _ => None
  end.

Theorem reset_exact p cap q :
  reset p cap = Some q <->
  p_refs p = [] /\ p_id p < 255 /\
  (forall s, In s (p_slots p) -> idle s = true) /\
  q = init_pool (S (p_id p)) cap.
Proof.
  unfold reset. destruct (p_refs p) as [|r rs]; [|intuition discriminate].
  destruct ((p_id p <? 255) && forallb idle (p_slots p)) eqn:H.
  - rewrite andb_true_iff, Nat.ltb_lt, forallb_forall in H. intuition congruence.
  - split; [discriminate|]. intros [_ [A [B _]]].
    apply Nat.ltb_lt in A. apply forallb_forall in B. rewrite A, B in H. discriminate.
Qed.

Inductive history : Pool -> Pool -> Prop :=
| stay p : history p p
| ordinary p op q r : step_pool p op = StepOk q -> history q r -> history p r
| replacement p cap q r : reset p cap = Some q -> history q r -> history p r.

(* Reclamation must advance the generation. Reset may return it to zero,
   but only in a strictly later pool. *)
Definition expired (h : Handle) (p : Pool) :=
  h_pool h < p_id p \/
  (h_pool h = p_id p /\ exists s, nth_error (p_slots p) (h_idx h) = Some s /\
                                    h_gen h < slot_gen s).

Theorem expiry_persists h p q :
  history p q -> pool_wf p -> expired h p -> expired h q.
Proof.
  intro H. induction H as [p|p op q r step _ IH|p cap q r fresh _ IH].
  - auto.
  - intros wf old. destruct (pool_capacity_invariant p op q wf step) as [wf' cap].
    apply IH; [assumption|]. unfold expired in *. rewrite (step_pool_preserves_id _ _ _ step).
    destruct old as [old|[id [s [at_s older]]]]; [now left|].
    right. split; [assumption|].
    assert (h_idx h < length (p_slots q)) as bound.
    { unfold pool_wf in *. rewrite wf', cap, <- wf. apply nth_error_Some. congruence. }
    apply nth_error_Some in bound.
    destruct (nth_error (p_slots q) (h_idx h)) as [t|] eqn:at_t; [|contradiction].
    exists t. split; [reflexivity|]. eapply Nat.lt_le_trans; [exact older|].
    eapply slot_generation_monotonic; eauto.
  - intros _ old. apply reset_exact in fresh as [_ [_ [_ ->]]].
    apply IH; [apply init_pool_wf|]. left. cbn. destruct old as [A|[A _]]; lia.
Qed.

Theorem no_resurrection {T} (fmt : Layout T) (l : Link T) p q :
  history p q -> pool_wf p -> expired (handle l) p ->
  resolve fmt q l = None /\ (forall bs, write_slot q (handle l) bs = None) /\
  borrow_reader q (handle l) = None /\ end_reader q (handle l) = None /\
  release_slot q (handle l) = None.
Proof.
  intros H wf old.
  assert (read_slot q (handle l) = None /\ (forall bs, write_slot q (handle l) bs = None) /\
          borrow_reader q (handle l) = None /\ end_reader q (handle l) = None /\
          release_slot q (handle l) = None) as [E rest].
  { destruct (expiry_persists _ _ _ H wf old) as [lt|[_ [s [where_s lt]]]].
    - apply cross_pool_handle_rejected. lia.
    - eapply stale_generation_handle_rejected; [exact where_s|lia]. }
  split; [unfold resolve; now rewrite E|exact rest].
Qed.

Theorem replacement_expires {T} (fmt : Layout T) l x p cap q :
  resolve fmt p l = Some x -> reset p cap = Some q -> expired (handle l) q.
Proof.
  intros resolved fresh. apply resolved_origin in resolved as [id _].
  apply reset_exact in fresh as [_ [_ [_ ->]]]. left. cbn. lia.
Qed.

Theorem restore_expires {T} (fmt : Layout T) l x p k q :
  resolve fmt p l = Some x ->
  (forall g bs r ep, nth_error (p_slots p) (h_idx (handle l)) = Some (SlotLive g bs r ep) -> k <= ep) ->
  restore_checkpoint p k = Some q -> expired (handle l) q.
Proof.
  intros resolved recent restored.
  apply resolved_origin in resolved as [id [bs [r [ep [slot _]]]]].
  specialize (recent _ _ _ _ slot). apply Nat.leb_le in recent.
  unfold restore_checkpoint in restored.
  destruct (has_hazard_ref _ _ _); [discriminate|].
  destruct (existsb _ _); [discriminate|].
  inversion restored; subst q. right. split; [exact id|].
  exists (SlotFree (S (h_gen (handle l)))). split; [|apply Nat.lt_succ_diag_r].
  cbn. rewrite nth_error_map, slot. cbn. now rewrite recent.
Qed.

Example reset_controls :
  let target := link (T := Node) (mkHandle 254 0 0) in
  let busy := mkPool 254 1 0 [SlotQuarantined 0 1] [] in
  let pinned := mkPool 254 1 0 [SlotLive 0 [1;254;0;0] 0 0] [mkSurvivingRef 254 0 0 0] in
  reset busy 1 = None /\ reset pinned 1 = None /\
  match reset (init_pool 254 1) 1 with
  | Some p => match add_node p 73 with
    | Added fresh q => resolve node_layout q target = None /\
        resolve node_layout q fresh = Some (node 73 (handle fresh)) /\ reset q 1 = None
    | _ => False end
  | _ => False end.
Proof. repeat split; reflexivity. Qed.

End PoolLifetime.
