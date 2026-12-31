(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool NArith.NArith Arith.PeanoNat.
Require Import packet_steps packet_guard_words.
Import ListNotations.

(* One linked caller for each conditional branch of the
   [entry guard](packet_guard_words.v#program), in instruction order. *)
Module PacketGuardMatrix.
Import PacketSteps.
Module G := PacketGuardWords.
Local Open Scope N_scope.

Definition conditional k :=
  match nth_error G.program k with
  | Some (G.BranchZero | G.BranchNonzero | G.BranchDifferent _ | G.BranchBelow) => true
  | _ => false
  end.

Definition sites := filter conditional (seq 0 (length G.program)).
Definition refusal i := F.guard i + G.jump_offset + 4.
Definition pcs i n := map (fun k => F.guard i + 4 * N.of_nat k) (seq 0 n).

Definition quiet row :=
  forallb (fun e => match e with Load _ _ _ _ | Store _ _ _ _ => false | _ => true end)
    (effects row).

Definition quiet_true row := quiet row = true.

Definition status s := match bank s 10 with C.Scalar 1 => true | _ => false end.

Definition check i :=
  let text := F.linked i in
  match run text (F.guard i) 2000 start with
  | Some (caller, s) =>
    match run text (refusal i) 68 s with
    | Some (checks, t) =>
      match run text (F.resume i) 2 t with
      | Some (reply, u) =>
        match run text halt 2000 u with
        | Some (exit, last) =>
          let rows := caller ++ checks ++ reply ++ exit in
          if stopped last && status u && forallb quiet (checks ++ reply) &&
             negb (existsb (fun r => F.raw i =? location r) rows) &&
             (if list_eq_dec N.eq_dec (map location checks) (pcs i (length checks)) then true else false)
          then Some (length checks, rows) else None
        | None => None end
      | None => None end
    | None => None end
  | None => None end.

Definition denied k (probe : F.Layout * list Sample) :=
  let '(i, rows) := probe in
  let text := F.linked i in
  exists caller checks reply exit s t u last,
    rows = caller ++ checks ++ reply ++ exit /\
    Steps text start rows last /\ stopped last = true /\ pc last = halt /\
    Steps text start caller s /\ pc s = F.guard i /\
    Steps text s checks t /\ map location checks = pcs i (S k) /\ pc t = refusal i /\
    Steps text t reply u /\ bank u 10 = C.Scalar 1 /\ pc u = F.resume i /\
    Forall quiet_true (checks ++ reply) /\ ~ In (F.raw i) (map location rows).

Theorem refusal_path i k rows :
  check i = Some (S k, rows) -> denied k (i, rows).
Proof.
  unfold check. set (text := F.linked i).
  destruct (run text (F.guard i) _ start) as [[a s]|] eqn:one; [|discriminate].
  destruct (run text (refusal i) _ s) as [[b t]|] eqn:two; [|discriminate].
  destruct (run text (F.resume i) _ t) as [[c u]|] eqn:three; [|discriminate].
  destruct (run text halt _ u) as [[d v]|] eqn:four; [|discriminate].
  destruct (_ && _) eqn:test; [|discriminate]. injection 1 as n <-.
  rewrite !andb_true_iff, negb_true_iff, forallb_forall in test.
  destruct test as [[[[done code] silent] outside] order].
  destruct (sound _ _ _ _ _ _ one) as [ha ga].
  destruct (sound _ _ _ _ _ _ two) as [hb gb].
  destruct (sound _ _ _ _ _ _ three) as [hc gc].
  destruct (sound _ _ _ _ _ _ four) as [hd gd].
  exists a, b, c, d, s, t, u, v. repeat split; try assumption.
  - exact (compose _ _ _ _ _ _ ha (compose _ _ _ _ _ _ hb (compose _ _ _ _ _ _ hc hd))).
  - rewrite <- n. destruct (list_eq_dec _ _ _) in order; [assumption|discriminate].
  - unfold status in code. destruct (bank u 10); try discriminate.
    destruct bits as [|[p|p|]]; discriminate || reflexivity.
  - now apply Forall_forall.
  - rewrite in_map_iff. intros [r [eq member]].
    assert (hit : existsb (fun r => F.raw i =? location r) (a ++ b ++ c ++ d) = true).
    { apply existsb_exists. exists r. split; [exact member|now apply N.eqb_eq]. }
    congruence.
Qed.

Theorem complete probes :
  Forall2 denied sites probes ->
  forall k op, nth_error G.program k = Some op -> conditional k = true ->
    exists probe, In probe probes /\ denied k probe.
Proof.
  intros paths k op at_site is_branch.
  assert (present : In k sites).
  { apply filter_In. split; [|assumption]. apply in_seq. split; [apply Nat.le_0_l|].
    apply nth_error_Some. now rewrite at_site. }
  clear at_site is_branch. induction paths as [|x y xs ys path rest ih]; [contradiction|].
  destruct present as [<-|later].
  - exists y. now split; [left|].
  - destruct (ih later) as [probe [member proof]]. exists probe. now split; [right|].
Qed.

End PacketGuardMatrix.
