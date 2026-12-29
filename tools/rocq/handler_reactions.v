(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
Require Import handler_request.
Import ListNotations HandlerRequest.

(* Lower [request terms](handler_request.v#request) to a forward-only
   reaction table. A PC denotes the suffix beginning at the next row.
   Relative skips are in whole rows, from the end of the branch. *)
Module HandlerReactions.

Inductive Instruction :=
| Branch (site skip : nat)
| Act (e : Event)
| Return (r : Exit).

Fixpoint lower t : list Instruction :=
  match t with
  | Stop r => [Return r]
  | Emit e k => Act e :: lower k
  | Ask site yes no =>
      let left_code := lower yes in
      Branch site (length left_code) :: left_code ++ lower no
  end.

(* Local work charges include a bounded gap for each pending visit. *)
Definition charge e :=
  match e with
  | ParkHelper => 5 | ParkChild => 7 | Cleanup => 3 | Commit => 2
  | _ => 1
  end.

Fixpoint elapsed (a : Answers) t :=
  match t with
  | Stop _ => 1
  | Emit e k => charge e + elapsed a k
  | Ask i l r => S (if a i then elapsed a l else elapsed a r)
  end.

Fixpoint bound t :=
  match t with
  | Stop _ => 1
  | Emit e k => charge e + bound k
  | Ask _ l r => S (Nat.max (bound l) (bound r))
  end.

Theorem duration a t : elapsed a t <= bound t.
Proof.
  induction t as [r|e k IH|i l L r R]; cbn; try lia.
  destruct (a i); lia.
Qed.

Inductive State :=
| Running (code : list Instruction) (trace : list Event) (ticks : nat)
| Halted (outcome : Exit) (trace : list Event) (ticks : nat).

Definition step (a : Answers) s :=
  match s with
  | Running (i :: rest) log ticks =>
      match i with
      | Branch site skip => Running (if a site then rest else skipn skip rest) log (S ticks)
      | Act e => Running rest (log ++ [e]) (ticks + charge e)
      | Return r => Halted r log (S ticks)
      end
  | _ => s
  end.

Fixpoint run a n s :=
  match n with 0 => s | S fuel => run a fuel (step a s) end.

Lemma resume a before after s :
  run a after (run a before s) = run a (before + after) s.
Proof. revert s. induction before; intro s; cbn; auto. Qed.

Fixpoint depth t :=
  match t with
  | Stop _ => 1
  | Emit _ k => S (depth k)
  | Ask _ l r => S (Nat.max (depth l) (depth r))
  end.

Lemma fits t : depth t <= length (lower t).
Proof.
  induction t; cbn [depth lower length]; try rewrite length_app; lia.
Qed.

Theorem simulate a t : forall fuel tail log ticks,
  depth t <= fuel ->
  run a fuel (Running (lower t ++ tail) log ticks) =
    Halted (snd (path a t)) (log ++ fst (path a t)) (ticks + elapsed a t).
Proof.
  induction t as [r|e k IH|i l L r R]; intros [|n] tail log ticks H;
    cbn [depth] in H; try lia;
    cbn [run step lower path app elapsed fst snd].
  - rewrite app_nil_r, Nat.add_1_r. clear H. induction n; cbn; auto.
  - rewrite IH by lia. destruct (path a k). cbn.
    rewrite <- app_assoc, Nat.add_assoc. reflexivity.
  - rewrite <- app_assoc. destruct (a i).
    + rewrite L by lia. f_equal. lia.
    + rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn].
      rewrite R by lia. f_equal. lia.
Qed.

Theorem every_cut a t cut :
  cut <= length (lower t) ->
  let saved := run a cut (Running (lower t) [] 0) in
  run a (length (lower t) - cut) saved =
    Halted (snd (path a t)) (fst (path a t)) (elapsed a t).
Proof.
  intro C. cbv zeta. rewrite resume.
  replace (cut + (length (lower t) - cut)) with (length (lower t)) by lia.
  pose proof (simulate a t _ [] [] 0 (fits t)) as H.
  now rewrite app_nil_r in H.
Qed.

Theorem resource_exits a :
  let s := run a (length (lower request)) (Running (lower request) [] 0) in
  match s with
  | Running _ _ _ => False
  | Halted r es time => follows Dormant es r /\ time <= bound request
  end.
Proof.
  cbv zeta. pose proof (every_cut a request 0 (Nat.le_0_l _)) as E.
  cbn [run] in E. rewrite Nat.sub_0_r in E. rewrite E.
  split; [apply protocol|apply duration].
Qed.

Definition action_code e :=
  match e with
  | EnterHelper => 0 | ParkHelper => 1 | TakeHelper => 2 | DropHelper => 3
  | Full => 4 | Spawn => 5 | ParkChild => 6 | JoinOk => 7
  | JoinFailed => 8 | JoinCancelled => 9 | Accept => 10 | Commit => 11
  | TooLate => 12 | Cleanup => 13 | Repeated => 14 | Release => 15
  end.

Definition exit_code r :=
  match r with
  | Success => 0 | Cancelled => 1 | Failure => 2 | NoSpace => 3 | Held => 4
  end.

Definition encode i :=
  match i with
  | Branch site skip => (0, site, skip)
  | Act e => (1, action_code e, charge e)
  | Return r => (2, exit_code r, 0)
  end.

Theorem unambiguous a b : encode a = encode b -> a = b.
Proof.
  destruct a as [i n|e|r], b as [j m|f|s]; cbn; try discriminate.
  - congruence.
  - destruct e, f; first [reflexivity | discriminate].
  - destruct r, s; first [reflexivity | discriminate].
Qed.

Definition worst (site : nat) := existsb (Nat.eqb site) [1;4;7;8].

Theorem attained : elapsed worst request = bound request.
Proof. reflexivity. Qed.

End HandlerReactions.
