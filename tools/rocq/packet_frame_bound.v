(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Bool.Bool Lists.List NArith.NArith Lia.
Require Import packet_guard_words packet_image_flow.
Import ListNotations PacketImageFlow.

(* Charge each active [procedure](packet_image_flow.v) its entire reservation
   throughout setup and teardown. The caller owns the argument objects.
   The harness supplies the backing stack and has no local frame. *)
Module PacketFrameBound.
Local Open Scope N_scope.

Inductive Role := Harness | Caller | Compiled.
Record Region := region {
  role : Role;
  start : N;
  stop : N;
  size : N;
  peak : N
}.

Fixpoint owner (rs : list Region) pc :=
  match rs with
  | [] => region Harness 0 0 0 0
  | r :: tail => if (start r <=? pc) && (pc <? stop r) then r else owner tail pc
  end.

Definition charge rs pc := size (owner rs pc).
Definition budget rs pc := peak (owner rs pc).

(* Check the stack-pointer updates and the saved links. Ordinary body
   instructions may neither replace csp nor perform a return. *)
Definition ordinary w :=
  (bits w 0 7 =? 0x23) || (bits w 0 7 =? 0x63) ||
  (negb (bits w 7 5 =? 2) && negb (w =? 0x8067)).

Inductive Phase := CopyOld | Reserve | SaveOld | Push | Work | Pop | Restore | Exit.
Definition phase r pc :=
  let offset := pc - start r in
  let left := stop r - pc in
  if match role r with Harness => true | _ => false end then Work
  else if left =? 4 then Exit
  else if left =? 8 then Restore
  else if left =? 12 then Pop
  else match role r with
       | Compiled => if offset =? 0 then CopyOld else if offset =? 4 then Reserve
                     else if offset =? 8 then SaveOld else if offset =? 12 then Push else Work
       | _ => if offset =? 0 then Reserve else if offset =? 4 then Push else Work
       end.

Definition frame_word r pc w :=
  (pc <? stop r) &&
  match role r with
  | Harness => (size r =? 0) && negb (w =? 0x8067)
  | Caller =>
    (size r =? 320) && (start r + 20 <=? stop r) &&
    match phase r pc with
    | Reserve => w =? 0xec01115b
    | Push => w =? 0x12114823
    | Work => ordinary w
    | Pop => w =? 0x1301208f
    | Restore => w =? 0x1401115b
    | Exit => w =? 0x8067
    | _ => false
    end
  | Compiled =>
    (16 <=? size r) && (size r <=? 2048) && (size r mod 16 =? 0) &&
    (start r + 28 <=? stop r) &&
    match phase r pc with
    | CopyOld => w =? 0xfea10f5b
    | Reserve => w =? 0x1115b + (4096 - size r) * 2^20
    | SaveOld => w =? 0x01e14023
    | Push => w =? 0x00114423
    | Work => ordinary w
    | Pop => w =? 0x0081208f
    | Restore => w =? 0x0001210f
    | Exit => w =? 0x8067
    end
  end.

Definition local_edge rs pc dst :=
  let r := owner rs pc in
  (start (owner rs dst) =? start r) &&
  ((dst =? pc + 4) ||
   match role r with
   | Harness => true
   | Caller => (start r + 8 <=? dst) && (dst + 12 <=? stop r)
   | Compiled => (start r + 16 <=? dst) && (dst + 12 <=? stop r)
   end).

Definition cost_ok rs pc (choice : list N) :=
  match choice with
  | [] => true
  | [dst] => budget rs dst <=? budget rs pc
  | [dst; back] =>
    (budget rs back <=? budget rs pc) &&
    (budget rs dst + charge rs back <=? budget rs pc)
  | _ => false
  end.

Definition shape_ok rs pc (choice : list N) :=
  match choice with
  | [] => true
  | [dst] => local_edge rs pc dst
  | [dst; back] => (start (owner rs dst) =? dst) && local_edge rs pc back
  | _ => false
  end.

Definition check_cell rs (cell : N * N) :=
  let '(pc, w) := cell in
  frame_word (owner rs pc) pc w &&
  forallb (shape_ok rs pc) (successors pc w) &&
  forallb (cost_ok rs pc) (successors pc w).

Definition planned i rs bound :=
  (budget rs base <=? bound) &&
  (start (owner rs (raw i)) =? raw i) &&
  (start (owner rs (site i)) =? start (owner rs (resume i))) &&
  cost_ok rs (site i) [raw i; resume i] &&
  forallb (fun r => size r <=? peak r) rs &&
  forallb (check_cell rs) (code i).

Fixpoint reserved rs (stack : list frame) :=
  match stack with
  | [] => 0
  | f :: rest => charge rs (fst f) + reserved rs rest
  end.

(* Each suspended caller keeps enough space for its most expensive
   subsequent call. Sibling calls can use the same space. *)
Fixpoint funded rs bound (stack : list frame) : Prop :=
  match stack with
  | [] => True
  | f :: rest => budget rs (fst f) + reserved rs rest <= bound /\ funded rs bound rest
  end.

Lemma local_cost rs bound pc context rest choice :
  cost_ok rs pc choice = true -> funded rs bound ((pc, context) :: rest) ->
  funded rs bound (map (fun dst => (dst, context)) choice ++ rest).
Proof.
  intros ok [enough tail].
  destruct choice as [|dst [|back [|x more]]]; try exact tail; try discriminate;
    cbn [cost_ok] in ok; cbn [funded map app reserved fst] in *.
  - apply N.leb_le in ok. split; [lia|assumption].
  - rewrite andb_true_iff, !N.leb_le in ok. split; [lia|split; [lia|assumption]].
Qed.

Theorem funding_preserved i rs bound stack :
  planned i rs bound = true -> reachable i stack -> funded rs bound stack.
Proof.
  unfold planned. rewrite !andb_true_iff. intros [[[[[initial _] _] entry] _] all] path.
  induction path as [|stack next _ ih step_taken].
  - cbn [funded fst reserved]. apply N.leb_le in initial. split; [lia|exact I].
  - inversion step_taken as [pc w context rest choices member choice|args r context rest bounds]; subst.
    + apply forallb_forall with (x := (pc, w)) in all; [|exact member].
      unfold check_cell in all. apply andb_true_iff in all as [_ costs].
      eapply local_cost; [|exact ih]. apply forallb_forall with (x := choices) in costs; assumption.
    + cbn [cost_ok] in entry. rewrite andb_true_iff, !N.leb_le in entry.
      destruct ih as [enough tail]. cbn [fst] in enough.
      unfold dispatch. destruct (PacketGuardWords.run PacketGuardWords.program args r);
        cbn [app funded reserved fst]; repeat split; try assumption; lia.
Qed.

Lemma sized_regions rs pc :
  forallb (fun r => size r <=? peak r) rs = true -> charge rs pc <= budget rs pc.
Proof.
  unfold charge, budget. induction rs as [|r rest ih]; [intros; reflexivity|].
  cbn [forallb owner]. rewrite andb_true_iff. intros [fits others].
  destruct ((start r <=? pc) && (pc <? stop r)); [now apply N.leb_le|now apply ih].
Qed.

Theorem frame_bound i rs bound stack :
  planned i rs bound = true -> reachable i stack -> reserved rs stack <= bound.
Proof.
  intros plan path.
  pose proof (funding_preserved i rs bound stack plan path) as funds.
  destruct stack as [|[pc context] rest]; [apply N.le_0_l|].
  destruct funds as [enough _]. cbn [reserved fst] in *.
  unfold planned in plan. apply andb_true_iff in plan as [plan _].
  apply andb_true_iff in plan as [_ sizes].
  pose proof (sized_regions rs pc sizes). lia.
Qed.

End PacketFrameBound.
