(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
Require Import bounded_pool.
Import ListNotations BoundedPool.

Module PoolLinks.

(* A weak link does not pin its target. Each access checks the current pool.
   The client fixes the element and encoding for the lifetime of the pool. *)
Record Link (T : Type) := link { handle : Handle }.
Arguments link {T}.
Arguments handle {T}.

Record Layout (T : Type) := layout {
  width : nat;
  encode : T -> list nat;
  decode : list nat -> option T;
  round_trip : forall x, decode (encode x) = Some x
}.
Arguments width {T}.
Arguments encode {T}.
Arguments decode {T}.

Definition fits {T} (fmt : Layout T) (bs : list nat) :=
  (length bs <=? width fmt) && forallb (fun n => n <=? 255) bs.

Definition resolve {T} (fmt : Layout T) (p : Pool) (l : Link T) : option T :=
  match read_slot p (handle l) with
  | Some bs => if fits fmt bs then decode fmt bs else None
  | None => None
  end.

Definition replace {T} (fmt : Layout T) (p : Pool) (l : Link T) (x : T) : option Pool :=
  let bs := encode fmt x in
  if fits fmt bs then
    match step_pool p (OpWrite (p_id p) (handle l) bs) with
    | StepOk next => Some next
    | StepRefused _ => None
    end
  else None.

(* The initializer sees the candidate identity, never uninitialized bytes.
   A pure callback can publish it only as part of a successful allocation. *)
Inductive Outcome (T : Type) :=
| Added (l : Link T) (next : Pool)
| Full
| Cancelled
| Unrepresentable.
Arguments Added {T}.
Arguments Full {T}.
Arguments Cancelled {T}.
Arguments Unrepresentable {T}.

Definition add_with {T} (fmt : Layout T) (p : Pool)
    (build : Link T -> option T) : Outcome T :=
  match find_free_slot_aux 0 (p_slots p) with
  | None => Full
  | Some (i, g) =>
      let l := link (mkHandle (p_id p) i g) in
      match build l with
      | None => Cancelled
      | Some x =>
          let bs := encode fmt x in
          if fits fmt bs then
            Added l (mkPool (p_id p) (p_cap p) (p_epoch p)
              (update_nth i (fun _ => SlotLive g bs 0 (p_epoch p)) (p_slots p))
              (p_refs p))
          else Unrepresentable
      end
  end.

Theorem published_initialization {T} (fmt : Layout T) p build l next :
  add_with fmt p build = Added l next ->
  resolve fmt p l = None /\
  exists x, build l = Some x /\ fits fmt (encode fmt x) = true /\
    alloc p (encode fmt x) = AllocOk (handle l) next /\
    resolve fmt next l = Some x /\
    forall other, h_idx (handle other) <> h_idx (handle l) ->
      resolve fmt next other = resolve fmt p other.
Proof.
  unfold add_with.
  destruct (find_free_slot_aux 0 (p_slots p)) as [[i g]|] eqn:Hfree; [|discriminate].
  destruct (build (link (mkHandle (p_id p) i g))) as [x|] eqn:Hbuild; [|discriminate].
  destruct (fits fmt (encode fmt x)) eqn:Hfit; [|discriminate].
  intro H. inversion H; subst l next; clear H.
  pose proof Hfree as Hslot.
  apply find_free_slot_aux_some in Hslot as [_ [_ Hslot]]. rewrite Nat.sub_0_r in Hslot.
  split.
  - unfold resolve, read_slot. cbn. now rewrite Nat.eqb_refl, Hslot.
  - exists x. split; [exact Hbuild|]. split; [exact Hfit|]. split.
    + unfold alloc. now rewrite Hfree.
    + split.
      * unfold resolve, read_slot. cbn. rewrite Nat.eqb_refl.
        rewrite (nth_error_update_nth_same _ _ _ _ _ Hslot), Nat.eqb_refl, Hfit.
        apply round_trip.
      * intros other Hne. unfold resolve, read_slot. cbn in *.
        rewrite nth_error_update_nth_other; congruence.
Qed.

Theorem resolved_origin {T} (fmt : Layout T) p l x :
  resolve fmt p l = Some x ->
  h_pool (handle l) = p_id p /\
  exists bs readers epoch,
    nth_error (p_slots p) (h_idx (handle l)) =
      Some (SlotLive (h_gen (handle l)) bs readers epoch) /\
    fits fmt bs = true /\ decode fmt bs = Some x.
Proof.
  unfold resolve, read_slot.
  destruct (h_pool (handle l) =? p_id p) eqn:Hid; [|discriminate].
  destruct (nth_error (p_slots p) (h_idx (handle l))) as [[g|g bs rs ep|g rs]|]; try discriminate.
  destruct (h_gen (handle l) =? g) eqn:Hgen; [|discriminate].
  destruct (fits fmt bs) eqn:Hfit; [|discriminate].
  intro H. split; [now apply Nat.eqb_eq|].
  apply Nat.eqb_eq in Hgen. rewrite Hgen. exists bs, rs, ep. auto.
Qed.

Theorem replacement_requires_quiescence {T} (fmt : Layout T) p l x next :
  replace fmt p l x = Some next ->
  fits fmt (encode fmt x) = true /\
  (exists old ep, nth_error (p_slots p) (h_idx (handle l)) =
    Some (SlotLive (h_gen (handle l)) old 0 ep)) /\
  has_surviving_ref_for_slot (p_id p) (h_idx (handle l)) (p_refs p) = false.
Proof.
  unfold replace. destruct (fits fmt (encode fmt x)); [|discriminate].
  destruct (step_pool p _) eqn:Hstep; [|discriminate].
  intros _. split; [reflexivity|]. eapply write_requires_quiescence. exact Hstep.
Qed.

Theorem replacement_readback {T} (fmt : Layout T) p l x next :
  replace fmt p l x = Some next ->
  resolve fmt next l = Some x /\
  forall other, h_idx (handle other) <> h_idx (handle l) ->
    resolve fmt next other = resolve fmt p other.
Proof.
  unfold replace, step_pool, check_live_handle.
  destruct (fits fmt (encode fmt x)) eqn:Hfit; [|discriminate].
  destruct (h_pool (handle l) =? p_id p) eqn:Hid; cbn [negb]; [|discriminate].
  destruct (nth_error (p_slots p) (h_idx (handle l))) as [[g|g bs rs ep|g rs]|] eqn:Hslot;
    try discriminate; destruct (h_gen (handle l) =? g) eqn:Hgen; try discriminate.
  destruct (slot_quiescent p (h_idx (handle l)) rs); [|discriminate].
  intro H. inversion H; subst next. unfold resolve, read_slot. cbn. split.
  - rewrite Hid, (nth_error_update_nth_same _ _ _ _ _ Hslot), Hgen, Hfit.
    apply round_trip.
  - intros other Hne. rewrite nth_error_update_nth_other; congruence.
Qed.

(* One byte each for the value, pool, index and generation. Overflow refuses
   the encoding, so no generation can wrap into a previously published link. *)
Record Node := node { value : nat; child : Handle }.
Definition child_link (n : Node) : Link Node := link (child n).
Definition node_layout : Layout Node.
Proof.
  refine (layout Node 4
    (fun n => [value n; h_pool (child n); h_idx (child n); h_gen (child n)])
    (fun bs => match bs with
               | [v; pid; i; g] => Some (node v (mkHandle pid i g))
               | _ => None
               end) _).
  intros [v [pid i g]]. reflexivity.
Defined.

Definition add_node p v :=
  add_with node_layout p (fun self => Some (node v (handle self))).

Definition set_child p (root target : Link Node) :=
  match resolve node_layout p root, resolve node_layout p target with
  | Some n, Some _ => replace node_layout p root (node (value n) (handle target))
  | _, _ => None
  end.

Definition follow p root :=
  match resolve node_layout p root with
  | Some n => resolve node_layout p (child_link n)
  | None => None
  end.

Example graph_reuse :
  match add_node (init_pool 1 2) 42 with
  | Added root p =>
    match add_node p 73 with
    | Added target q =>
      match set_child q root target with
      | Some r =>
        match release_slot r (handle target) with
        | Some s =>
          match reclaim_slot s 1 with
          | Some t =>
            match add_node t 99 with
            | Added fresh u =>
              follow p root = Some (node 42 (handle root)) /\
              follow r root = Some (node 73 (handle target)) /\
              follow u root = None /\ set_child u root target = None /\
              follow u fresh = Some (node 99 (handle fresh)) /\ add_node u 1 = Full
            | _ => False end
          | _ => False end
        | _ => False end
      | _ => False end
    | _ => False end
  | _ => False end.
Proof. repeat split; reflexivity. Qed.

Example guarded_publication :
  let p := init_pool 1 1 in
  add_with node_layout p (fun _ => None) = Cancelled /\
  add_node p 256 = Unrepresentable /\
  add_node (mkPool 1 1 0 [SlotFree 256] []) 42 = Unrepresentable /\
  match add_node p 42 with
  | Added l q =>
    resolve node_layout q (link (mkHandle 2 0 0)) = None /\
    resolve node_layout q (link (mkHandle 1 1 0)) = None /\
    match borrow_reader q (handle l) with
    | Some r => set_child r l l = None /\ restore_checkpoint r 0 = None
    | None => False end /\
    match restore_checkpoint q 0 with
    | Some s => resolve node_layout s l = None
    | None => False end
  | _ => False end.
Proof. repeat split; reflexivity. Qed.

End PoolLinks.
