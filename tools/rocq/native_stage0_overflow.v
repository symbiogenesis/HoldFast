(* SPDX-License-Identifier: Apache-2.0 *)
(* The [caller](native_stage0_window.v#save) keeps its cursor in c2.
   The callee uses x5/c5 to transfer one overflow value at a time.
   Row 8 names offset zero, independently of the operand register. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_trace native_stage0_bank native_stage0_machine
  native_stage0_realization native_stage0_window native_stage0_return packet_steps.
Import ListNotations NativeStage0IR StageBank StageMachine StageRealization.

Module StageOverflow.
Module P := PacketSteps.
Module C := P.C.
Module W := StageWindow.
Module R := StageReturn.
Import PacketBlock.
Local Open Scope N_scope.

Definition rows := map N.of_nat (seq 8 82).
Definition store r zero (cap : bool) :=
  (if cap then 0x4023 else 0x3023) + 2 * 2^15 + W.source zero 5 * 2^20 +
    (W.offset r mod 32) * 2^7 + (W.offset r / 32) * 2^25.
Definition load r (cap : bool) :=
  (if cap then 0x200f else 0x3003) + 2 * 2^15 + 5 * 2^7 + W.offset r * 2^20.
Definition clear r := store r true false.
Definition choices r := (clear r,store r false false,store r false true,load r false,load r true).
Definition table := map choices rows.

Lemma decode_store s base r zero cap : In r rows -> P.bank s 2 = W.root base ->
  P.execute s (store r zero cap) =
    W.storing s (C.advance base (W.offset r)) (P.bank s (W.source zero 5)) cap.
Proof.
  intros member sp. do 82 (destruct member as [<-|member]; [destruct zero,cap;
    match goal with |- P.execute _ ?w = ?rhs =>
      change (P.transfer s w (P.F.bits w 7 5) (P.bank s (P.F.bits w 20 5)) (P.bank s 2) = rhs)
    end; rewrite sp; reflexivity|]). contradiction.
Qed.

Lemma decode_load s base r cap : In r rows -> P.bank s 2 = W.root base ->
  P.execute s (load r cap) = W.loading s (C.advance base (W.offset r)) 5 cap.
Proof.
  intros member sp. do 82 (destruct member as [<-|member]; [destruct cap;
    match goal with |- P.execute _ ?w = ?rhs =>
      change (P.transfer s w (P.F.bits w 7 5) (P.bank s (P.F.bits w 20 5)) (P.bank s 2) = rhs)
    end; rewrite sp; reflexivity|]). contradiction.
Qed.

Definition first n := (8 + Nat.min window n)%nat.
Definition area n child := map N.of_nat (seq (first n) (child-window)).
Definition row n i := N.of_nat (first n + i).
Definition reserved n child base := W.reserved n base /\ (child <= 82)%nat /\
  base + N.of_nat (saved n + overflow child) <= C.top.

Lemma member n child r : In r (area n child) <->
  N.of_nat (first n) <= r < N.of_nat (first n + (child-window)).
Proof.
  unfold area. rewrite in_map_iff. split.
  - intros [i [<- h]]. apply in_seq in h. lia.
  - intro h. exists (N.to_nat r). rewrite in_seq. lia.
Qed.

Theorem footprint n child base r : reserved n child base -> In r (area n child) ->
  In r rows /\ W.slot base r mod 8 = 0 /\
  base + N.of_nat (saved n) <= W.slot base r /\
  W.slot base r + 16 <= base + N.of_nat (saved n + overflow child).
Proof.
  intros [[_ [align _]] [bound _]] hit. apply member in hit.
  unfold first,window in hit. split.
  - unfold rows. apply in_map_iff. exists (N.to_nat r). rewrite in_seq. lia.
  - unfold W.slot,W.offset,saved,overflow,window. split; [|lia].
    replace (16 * (r - 8)) with ((2 * (r - 8)) * 8) by lia. rewrite N.Div0.mod_add.
    pose proof (N.div_mod base 16 ltac:(discriminate)).
    replace base with ((2 * (base / 16)) * 8) at 1 by lia. apply N.Div0.mod_mul.
Qed.

Lemma checked n child base r : reserved n child base -> In r (area n child) ->
  C.advance base (W.offset r) = W.slot base r /\
  W.allowed (W.slot base r) = true /\ (W.slot base r =? P.host) = false.
Proof.
  intros R H. destruct (footprint _ _ _ _ R H) as [_ [aligned [above below]]].
  destruct R as [[lo _] [_ hi]]. split.
  - unfold C.advance. apply N.mod_small. unfold W.slot in *. unfold C.top,C.stack in *. lia.
  - split.
    + unfold W.allowed. rewrite !andb_true_iff, !N.leb_le, N.eqb_eq. lia.
    + apply N.eqb_neq. unfold P.host,C.stack in *. lia.
Qed.

Lemma write_value n child base s r v zero : reserved n child base -> In r (area n child) ->
  P.stopped s = false -> P.bank s 2 = W.root base -> P.bank s (W.source zero 5) = v ->
  P.valid v = true ->
  exists t, Block [store r zero (W.tagged v)] s t /\ P.stopped t = false /\
    P.bank t = P.bank s /\ W.stored t (W.slot base r) v /\ W.outside base [r] s t.
Proof.
  intros R H running sp value ok.
  destruct (footprint _ _ _ _ R H) as [hit [align _]].
  destruct (checked _ _ _ _ R H) as [addr [guard away]].
  apply W.spill_value; try assumption. now rewrite (decode_store _ base),addr,value by assumption.
Qed.

Lemma separated n child base r k a : In r (area n child) -> In k (area n child) ->
  W.slot base r <= a < W.slot base r + 8 -> W.slot base k <= a < W.slot base k + 8 ->
  r = k.
Proof.
  intros R K. apply member in R,K. unfold first in R,K. unfold W.slot,W.offset. lia.
Qed.

Lemma sweep n child base s rs :
  reserved n child base -> incl rs (area n child) ->
  P.stopped s = false -> P.bank s 2 = W.root base -> P.bank s 0 = C.Scalar 0 ->
  exists t, Block (map clear rs) s t /\ P.stopped t = false /\ P.bank t = P.bank s /\
    W.erased base rs t /\ W.outside base rs s t.
Proof.
  revert s. induction rs as [|r rs ih]; intros s R inc running sp x0.
  - exists s. split; [constructor|]. split; [assumption|]. split; [reflexivity|].
    split; [intros k h; inversion h|intros q _; now split].
  - pose proof (inc _ (in_eq _ _)) as head.
    destruct (write_value n child base s r (C.Scalar 0) true R head running sp x0 eq_refl)
      as [t [step [ok [regs [here away]]]]].
    destruct (ih t R (fun k h => inc k (or_intror h)) ok) as [u [tail [live [same [kept far]]]]].
    + now rewrite regs.
    + now rewrite regs.
    + exists u. split.
      * change (Block ([clear r] ++ map clear rs) s u). eapply consecutive; eassumption.
      * split; [assumption|]. split; [congruence|]. split.
        -- intros k [<-|included]; [|now apply kept].
           destruct (in_dec N.eq_dec r rs); [now apply kept|].
           apply (W.keep _ _ _ _ here). intros a within. apply far.
           intros [j [belongs overlap]]. apply n0. replace r with j; [assumption|].
           eapply separated; [apply inc; now right|exact head|exact overlap|exact within].
        -- intros q disjoint.
           destruct (far q) as [bytes tags_ok].
           { intros [k [hit near]]. apply disjoint. exists k. split; [now right|exact near]. }
           unfold W.unchanged. rewrite bytes,tags_ok. apply away.
           intros [k [[<-|[]] near]]. apply disjoint. exists r. split; [now left|exact near].
Qed.

Theorem protected n child base s t :
  reserved n child base -> W.outside base (area n child) s t ->
  W.intact base (W.active n) s t.
Proof.
  intros [R _] frame q [r [hit near]]. apply frame.
  destruct (W.footprint _ _ _ R hit) as [_ [_ [_ bound]]].
  intros [k [in_area overlap]]. apply member in in_area.
  unfold W.slot,W.offset in *. unfold first in in_area. unfold saved in bound. lia.
Qed.

Local Open Scope nat_scope.

Definition represents n child base f s :=
  forall i, window <= i < child ->
    let v := R.physical (fetch f i) in
    W.stored s (W.slot base (row n (i-window))) v /\ P.valid v = true.

Lemma location n child i :
  window <= i < child -> In (row n (i-window)) (area n child).
Proof. intro bound. apply member. unfold row. lia. Qed.

Theorem spill compact n child base s b dst v :
  reserved n child base -> represents n child base (regs b) s ->
  window <= place compact dst < child ->
  P.stopped s = false -> P.bank s 2 = W.root base ->
  P.bank s 5 = R.physical v -> P.valid (R.physical v) = true ->
  let r := row n (place compact dst-window) in
  exists t, Block [store r false (W.tagged (R.physical v))] s t /\ P.stopped t = false /\
    P.bank t = P.bank s /\ represents n child base (regs (write compact b dst v)) t /\
    W.outside base [r] s t.
Proof.
  intros R data bound running sp value valid r.
  pose proof (location n _ _ bound) as hit. fold r in hit.
  destruct (write_value _ _ _ _ _ _ false R hit running sp value valid)
    as [t [step [ready [same [here away]]]]].
  exists t. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [|assumption].
  intros i range. cbn [regs write]. rewrite update. unfold upd_reg.
  destruct (Nat.eqb_spec i (place compact dst)) as [->|distinct]; [now split|].
  destruct (data i range) as [old ok]. split; [|assumption].
  apply (W.keep _ _ _ _ old). intros a within. apply away.
  intros [j [[<-|[]] overlap]].
  pose proof (separated _ _ _ _ _ _ hit (location n _ _ range) overlap within) as eq.
  unfold r,row in eq. lia.
Qed.

Theorem reload compact n child base s b src :
  reserved n child base -> represents n child base (regs b) s ->
  window <= place compact src < child ->
  P.stopped s = false -> P.bank s 2 = W.root base ->
  let r := row n (place compact src-window) in
  let v := read compact child b src in
  exists t, Block [load r (W.tagged (R.physical v))] s t /\
    P.stopped t = false /\ P.bank t 2 = W.root base /\
    P.bank t 5 = R.physical v /\ P.valid (P.bank t 5) = true /\ (forall j, j <> 5%N -> P.bank t j = P.bank s j) /\
    represents n child base (regs b) t /\ W.outside base [] s t.
Proof.
  intros R data bound running sp r v.
  pose proof (location n _ _ bound) as hit. fold r in hit.
  destruct (footprint _ _ _ _ R hit) as [member_row _].
  destruct (checked _ _ _ _ R hit) as [addr [guard _]].
  destruct (data _ bound) as [stored ok].
  unfold v,read. rewrite (proj2 (Nat.ltb_lt _ _) (proj2 bound)).
  pose (x := R.physical (fetch (regs b) (place compact src))).
  exists (PacketBlock.assign s 5 x). split.
  - eapply Next with (t := PacketBlock.assign s 5 x); [exact running| |reflexivity|constructor].
    rewrite (decode_load _ base),addr by assumption. eapply W.fill_value; [discriminate|assumption|exact stored|exact ok].
  - split; [reflexivity|]. split; [exact sp|]. split; [reflexivity|]. split; [exact ok|]. split.
    + intros j neq. cbn [PacketBlock.assign P.bank]. unfold P.replace. now rewrite (proj2 (N.eqb_neq j 5) neq).
    + split; [exact data|intros q _; now split].
Qed.

Lemma past_args args regs start i :
  start + length args <= i -> init_callee_regs_list args regs start i = VInt 0.
Proof.
  revert start. induction args as [|a args ih]; intros start H; [reflexivity|].
  cbn [length] in H. cbn [init_callee_regs_list].
  rewrite (proj2 (Nat.eqb_neq i start) ltac:(lia)). apply ih. lia.
Qed.

Definition callee compact n child b args :=
  Machine (memory b)
    (encode (fun i => if i <? child
       then init_callee_regs_list args (read compact n b) 0 (place compact i) else VInt 0))
    empty (fun _ => false).

Lemma initial compact n child base b args t :
  length args <= window -> W.erased base (area n child) t ->
  represents n child base (regs (callee compact n child b args)) t.
Proof.
  intros small zero i bound. cbn [callee regs]. rewrite encoded, (proj2 (Nat.ltb_lt _ _) (proj2 bound)).
  rewrite past_args.
  - split; [apply zero; now apply location|reflexivity].
  - unfold place. unfold window in *. repeat match goal with
    | |- context [if ?c then _ else _] => destruct c
    end; lia.
Qed.

Definition clean n child := map clear (area n child).
Definition prefix n child s :=
  W.select false (P.bank s) (W.table n) ++ clean n child.

Theorem prologue compact ks n child base a b args s :
  reserved n child base -> (P.stopped s = false /\ P.bank s 2 = W.root base) -> P.bank s 0 = C.Scalar 0 ->
  same compact ks n a b -> R.represents n (regs b) s ->
  length args <= window -> arguments compact args <= n ->
  exists t, Block (prefix n child s) s t /\ P.stopped t = false /\ P.bank t = P.bank s /\
    W.saved base (W.active n) (P.bank s) t /\
    W.outside base (W.active n ++ area n child) s t /\
    represents n child base (regs (callee compact n child b args)) t /\
    same compact [] child
      (mkState (st_mem a) (init_callee_regs_list args (st_regs a) 0)
        (init_frame_slots []) (fun _ => false))
      (callee compact n child b args).
Proof.
  intros R [running sp] x0 agrees rep short fits.
  destruct (W.save n base s _ false (proj1 R) (incl_refl _) running sp
    (fun r hit => proj2 (rep r hit))) as [u [saved [live [same_u [records away]]]]].
  destruct (sweep n child base u _ R (incl_refl _) live)
    as [t [cleared [ready [same_t [zero far]]]]]; [now rewrite same_u|now rewrite same_u|].
  exists t. split.
  - unfold prefix. rewrite (proj1 (W.selection _ _)).
    exact (consecutive _ _ _ _ _ saved cleared).
  - split; [assumption|]. split; [congruence|]. split.
    + intros r hit. apply (W.keep _ _ _ _ (records r hit)).
      intros q near. apply (protected _ _ _ _ _ R far). exists r. auto.
    + split.
      * intros q outside. destruct (far q) as [bytes tags].
        { intros [r [hit near]]. apply outside. exists r. split; [apply in_or_app; now right|exact near]. }
        unfold W.unchanged. rewrite bytes,tags. apply away.
        intros [r [hit near]]. apply outside. exists r. split; [apply in_or_app; now left|exact near].
      * split; [now apply initial|]. exact (call_entry compact ks n child a b args agrees fits).
Qed.

Theorem charge compact search env n f args dst room limit base :
  peak compact (S search) env n (IRCall f args dst) = Some limit -> limit <= room ->
  (C.stack <= base /\ base mod 16 = 0 /\ base + N.of_nat room <= C.top)%N ->
  exists body src extra, env f = ([],body,src) /\
    let child := span compact args body src in
    peak compact search env child body = Some extra /\
    saved n + overflow child + extra = limit /\
    (child <= 82 -> reserved n child base).
Proof.
  intros bound enough stack.
  destruct (R.charge _ _ _ _ _ _ _ _ _ _ bound enough stack)
    as [prefix_fits [body [src [extra [entry [cost [total _]]]]]]].
  exists body,src,extra. split; [exact entry|]. split; [exact cost|]. split; [exact total|].
  intro fits. split; [exact prefix_fits|]. split; [assumption|]. lia.
Qed.

Local Open Scope N_scope.

Definition move r (cap : bool) :=
  (if cap then 0xfea0005b else 0x13) + 5 * 2^7 + r * 2^15.
Definition moves := map (fun r => (move r false, move r true)) (W.active 24).
Definition error e := 0x13 + 5 * 2^7 + e * 2^20.
Definition errors := map error (map N.of_nat (seq 0 32)).

Lemma decode_move s r cap : In r (W.active 24) -> cap = W.tagged (P.bank s r) ->
  P.execute s (move r cap) =
    P.write s (P.pc s + 4) (P.returns s) 5
      (match P.bank s r with
       | C.Data _ _ _ _ => P.bank s r
       | C.Scalar x => C.Scalar (C.advance x 0) | _ => C.Unknown end).
Proof.
  intros member ->. do 24 (destruct member as [<-|member]; [
    match goal with |- context [P.bank s ?r] => destruct (P.bank s r) eqn:V end;
    match goal with V : P.bank s ?r = _ |- P.execute _ ?w = ?rhs =>
      change (P.write s (P.pc s + 4) (P.returns s) 5
        (P.compute w (P.bank s r) (P.bank s (P.F.bits w 20 5))) = rhs);
      rewrite V; reflexivity
    end|]). contradiction.
Qed.

Lemma fetch_hard s r v : In r (W.active 24) -> P.bank s r = R.physical v ->
  P.valid (P.bank s r) = true -> P.stopped s = false ->
  Block [move r (W.tagged (R.physical v))] s (PacketBlock.assign s 5 (R.physical v)).
Proof.
  intros hit value ok running. rewrite value in ok.
  eapply Next with (t := PacketBlock.assign s 5 (R.physical v)); [assumption| |reflexivity|constructor].
  rewrite decode_move, value by (assumption || now rewrite value).
  assert (result : (match R.physical v with
    | C.Data _ _ _ _ => R.physical v
    | C.Scalar x => C.Scalar (C.advance x 0) | _ => C.Unknown end)
    = R.physical v).
  { destruct v as [x|[tag lo len pos rd wr]].
    - cbn [R.physical W.tagged]. unfold C.advance. rewrite N.add_0_r, N.mod_small; [reflexivity|].
      now apply N.ltb_lt.
    - now destruct tag,rd. }
  rewrite result. unfold P.write. rewrite ok. reflexivity.
Qed.

Lemma fetch_error s e : e < 32 -> P.bank s 0 = C.Scalar 0 -> P.stopped s = false ->
  Block [error e] s (PacketBlock.assign s 5 (C.Scalar e)).
Proof.
  intros bound x0 running.
  assert (member : In e (map N.of_nat (seq 0 32))).
  { apply in_map_iff. exists (N.to_nat e). rewrite in_seq. lia. }
  eapply Next with (t := PacketBlock.assign s 5 (C.Scalar e)); [assumption| |reflexivity|constructor].
  assert (executed : P.execute s (error e) =
      Some ([P.Register 5 0 e],PacketBlock.assign s 5 (C.Scalar e))).
  { do 32 (destruct member as [<-|member]; [
      match goal with |- P.execute _ ?w = ?rhs =>
        change (P.write s (P.pc s + 4) (P.returns s) 5
          (P.compute w (P.bank s 0) (P.bank s (P.F.bits w 20 5))) = rhs)
      end; rewrite x0; reflexivity|]). contradiction. }
  exact executed.
Qed.

Local Open Scope nat_scope.

Definition select compact n child src out b :=
  match out with
  | Fault _ => []
  | Failed e => [error e]
  | Done =>
      let i := place compact src in
      let cap := W.tagged (R.physical (read compact child b src)) in
      [if i <? window then move (N.of_nat (8+i)) cap else load (row n (i-window)) cap]
  end.

Definition fits n child base out b s :=
  match out with
  | Fault _ => True
  | Failed e => (e < 32)%N
  | Done => R.represents child (regs b) s /\ represents n child base (regs b) s
  end.
Definition transfer t v := P.bank t 5 = R.physical v /\ P.valid (P.bank t 5) = true.
Definition carried compact child src out b t :=
  match out with
  | Fault _ => True
  | Failed e => transfer t (VInt e)
  | Done => transfer t (read compact child b src)
  end.

Theorem result compact n child base src out b s :
  reserved n child base -> fits n child base out b s -> place compact src < child ->
  P.stopped s = false -> P.bank s 2 = W.root base -> P.bank s 0 = C.Scalar 0 ->
  exists t, Block (select compact n child src out b) s t /\ P.stopped t = false /\
    P.bank t 2 = W.root base /\ P.bank t 0 = C.Scalar 0 /\ W.outside base [] s t /\
    P.bank t 6 = P.bank s 6 /\ carried compact child src out b t.
Proof.
  intros R fit bound running sp x0. destruct out as [|e|e].
  - destruct fit as [hardware soft_regs]. cbn [select carried].
    destruct (place compact src <? window) eqn:hard_reg.
    + apply Nat.ltb_lt in hard_reg.
      assert (hit : In (N.of_nat (8+place compact src)) (W.active child)) by (apply W.live; lia).
      destruct (hardware _ hit) as [value ok]. rewrite Nat2N.id in value.
      assert (all : In (N.of_nat (8+place compact src)) (W.active 24)).
      { apply W.live. unfold window in *. lia. }
      unfold read. rewrite (proj2 (Nat.ltb_lt _ _) bound). unfold fetch.
      rewrite (proj2 (Nat.ltb_lt _ _) hard_reg).
      eexists. split; [exact (fetch_hard _ _ _ all value ok running)|].
      split; [reflexivity|]. split; [exact sp|]. split; [exact x0|].
      split; [intros q _; now split|]. split; [reflexivity|]. rewrite value in ok. now split.
    + apply Nat.ltb_ge in hard_reg.
      destruct (reload compact n child base s b src R soft_regs (conj hard_reg bound) running sp)
        as [t [step [ready [stack [value [ok [other [_ away]]]]]]]].
      exists t. split; [exact step|]. split; [assumption|]. split; [assumption|].
      split; [now rewrite other by discriminate|]. split; [assumption|].
      split; [now rewrite other by discriminate|now split].
  - eexists. split; [exact (fetch_error _ _ fit x0 running)|]. split; [reflexivity|].
    split; [exact sp|]. split; [exact x0|]. split; [intros q _; now split|].
    split; [reflexivity|]. split; [reflexivity|]. change ((e <? 2^64)%N = true).
    apply N.ltb_lt. exact (N.lt_trans _ 32 (2^64) fit eq_refl).
  - exists s. split; [constructor|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
    split; [intros q _; now split|now split].
Qed.

Definition suffix compact n child src out b s :=
  select compact n child src out b ++ clean n child ++
    W.select true (P.bank s) (W.table n) ++ map snd (W.table n).

(* The IR destination update consumes only x5/c5. The caller's hardware
   registers come from the loads, its own overflow from its suspended file. *)
Definition publish compact caller t dst out b (log : list StageTrace.event) :=
  let loaded := R.from_bank caller t in
  let base := Machine (memory b) (regs loaded) (private caller) (loans caller) in
  match out with
  | Fault e => (Fault e,base,log)
  | _ => (Done,write compact base dst (R.logical (P.bank t 5)),log)
  end.

Lemma published compact ks n child a caller t dst src out b log x :
  same compact ks n a (R.from_bank caller t) ->
  carried compact child src out b t -> place compact src < child ->
  outcome compact [] child x (Some (out,b,log)) ->
  outcome compact ks n (option_map (fun '(r,l) => (StageTrace.resume a dst src r,l)) x)
    (Some (publish compact caller t dst out b log)).
Proof.
  intros [_ [L [R S]]] value bound.
  destruct x as [[[] l]|],out; cbn [outcome]; try contradiction.
  all: intros [E [[M [_ [U _]]] F]]; try contradiction; cbn [res_state] in U;
    cbn [carried] in value;
    try (match type of value with transfer _ _ => destruct value as [value valid]; rewrite value in valid end);
    cbn [option_map StageTrace.resume publish outcome res_state]; unfold same;
    cbn [st_regs st_slots st_mem st_loans write regs memory loans private];
    try rewrite (lookup _ _ _ _ src U bound); try rewrite value; try rewrite R.inverse by assumption; try subst;
    repeat split; try assumption; now apply updated.
Qed.

Lemma combine base rs us s t u :
  W.outside base rs s t -> W.outside base us t u -> W.outside base (rs ++ us) s u.
Proof.
  intros pre post q far. destruct (post q) as [bytes tags].
  { intros [r [hit near]]. apply far. exists r. split; [apply in_or_app; now right|exact near]. }
  unfold W.unchanged. rewrite bytes,tags. apply pre.
  intros [r [hit near]]. apply far. exists r. split; [apply in_or_app; now left|exact near].
Qed.

Theorem epilogue compact ks n child base a caller s src out b u :
  reserved n child base -> same compact ks n a caller -> R.represents n (regs caller) s ->
  W.saved base (W.active n) (P.bank s) u ->
  (P.stopped u = false /\ P.bank u 2 = W.root base) -> P.bank u 0 = C.Scalar 0 ->
  fits n child base out b u -> place compact src < child ->
  exists t, Block (suffix compact n child src out b s) u t /\ P.stopped t = false /\
    P.bank t 6 = P.bank u 6 /\ R.represents n (regs caller) t /\
    W.erased base (area n child ++ W.active n) t /\
    W.outside base (area n child ++ W.active n) u t /\
    carried compact child src out b t /\
    forall dst log x, outcome compact [] child x (Some (out,b,log)) ->
      outcome compact ks n (option_map (fun '(r,l) => (StageTrace.resume a dst src r,l)) x)
        (Some (publish compact caller t dst out b log)).
Proof.
  intros R initial rep records [running sp] x0 fit bound.
  destruct (result compact n child base src out b u R fit bound running sp x0)
    as [v [get [live [stack [fixed [far [cold value]]]]]]].
  destruct (sweep n child base v _ R (incl_refl _) live stack fixed)
    as [w [cleared [ready [regs_w [zero apart]]]]].
  pose proof (combine _ _ _ _ _ _ far apart) as untouched. cbn [app] in untouched.
  destruct (W.restore n base w _ (P.bank s) (proj1 R) (incl_refl _) ready)
    as [y [restored loaded]].
  - now rewrite regs_w.
  - exact (fun r hit => proj2 (rep r hit)).
  - intros r hit. apply (W.keep _ _ _ _ (records r hit)).
    intros q near. apply (protected _ _ _ _ _ R untouched). exists r. auto.
  - pose proof (R.reloaded compact ks n a caller s w y initial rep loaded) as reloaded.
    destruct loaded as [active [mem [tags [restored_regs other]]]].
    destruct (W.cleanup n base y (proj1 R) active)
      as [t [wipe [done [same_t [clean_t outside]]]]].
    + rewrite other,regs_w; [assumption|rewrite W.live; lia].
    + rewrite other,regs_w; [assumption|rewrite W.live; lia].
    + exists t. split.
      * unfold suffix. rewrite (proj1 (proj2 (W.selection _ _))), W.wipe_words.
        exact (consecutive _ _ _ _ _ get
          (consecutive _ _ _ _ _ cleared (consecutive _ _ _ _ _ restored wipe))).
      * assert (last : W.outside base (W.active n) w t).
        { intros q disjoint. specialize (outside q disjoint). unfold W.unchanged in outside.
          now rewrite mem,tags in outside. }
        assert (delivered : carried compact child src out b t).
        { destruct out; cbn [carried] in *; try exact I; unfold transfer in *.
          all: rewrite same_t,other,regs_w; [assumption|rewrite W.live; lia]. }
        split; [assumption|].
        split; [rewrite same_t,other,regs_w; [assumption|rewrite W.live; lia]|].
        split; [intros r hit; rewrite same_t,restored_regs by assumption; now apply rep|].
        split.
        -- intros r hit. apply in_app_or in hit as [slot|slot]; [|now apply clean_t].
           apply (W.keep _ _ _ _ (zero r slot)). intros q near. apply last.
           intros [k [caller_slot overlap]].
           destruct (footprint _ _ _ _ R slot) as [_ [_ [lo _]]].
           destruct (W.footprint _ _ _ (proj1 R) caller_slot) as [_ [_ [_ hi]]]. lia.
        -- split; [eapply combine; eassumption|]. split; [assumption|].
           intros dst log x. apply (published compact ks n child a caller t dst src out b log x);
             try assumption. unfold R.from_bank in *. now rewrite same_t.
Qed.

(* Check each lowered call at its own argument and return positions.
   Inspect both branches and descend into the same static dispatch table
   as the [peak calculation](native_stage0_machine.v#peak). *)
Fixpoint eligible compact search (env : FuncEnv) code :=
  match search with
  | O => false
  | S d =>
    let next := eligible compact d env in
    match code with
    | IRSeq a b | IRBranch _ a b => next a && next b
    | IRLoop _ _ body | IRFrame _ body => next body
    | IRCall f args _ =>
      match env f with
      | ([],body,src) => (length args <=? window) &&
          (span compact args body src <=? 82) && next body
      | _ => false
      end
    | IRUnknownOp _ => false
    | IRFailExit e => (e <? 32)%N
    | _ => true
    end
  end.

Definition both env code := eligible false 256 env code && eligible true 256 env code.

Theorem call compact ks n base search env f args dst room limit a b s :
  eligible compact (S search) env (IRCall f args dst) = true ->
  peak compact (S search) env n (IRCall f args dst) = Some limit -> limit <= room ->
  (C.stack <= base /\ base mod 16 = 0 /\ base + N.of_nat room <= C.top)%N ->
  W.entry base s -> P.bank s 0 = C.Scalar 0 -> same compact ks n a b ->
  R.represents n (regs b) s -> arguments compact args <= n ->
  exists body src extra, env f = ([],body,src) /\
    let child := span compact args body src in
    eligible compact search env body = true /\
    peak compact search env child body = Some extra /\
    saved n + overflow child + extra = limit /\
    exists t, ran (prefix n child s) s t /\ P.bank t = P.bank s /\
      represents n child base (regs (callee compact n child b args)) t /\
      same compact [] child
        (mkState (st_mem a) (init_callee_regs_list args (st_regs a) 0)
          (init_frame_slots []) (fun _ => false))
        (callee compact n child b args) /\
      forall u out final log x, W.entry base u -> P.bank u 0 = C.Scalar 0 ->
        W.intact base (W.active n) t u -> fits n child base out final u ->
        outcome compact [] child x (Some (out,final,log)) ->
        exists v, ran (suffix compact n child src out final s) u v /\
          W.erased base (area n child ++ W.active n) v /\
          W.outside base (area n child ++ W.active n) u v /\
          outcome compact ks n (option_map (fun '(r,l) => (StageTrace.resume a dst src r,l)) x)
            (Some (publish compact b v dst out final log)).
Proof.
  intros valid budget enough stack entry x0 source caller granted.
  destruct (charge _ _ _ _ _ _ _ _ _ _ budget enough stack)
    as [body [src [extra [lookup [cost [total reserve]]]]]].
  cbn [eligible] in valid. rewrite lookup in valid. rewrite !andb_true_iff, !Nat.leb_le in valid.
  destruct valid as [[small bound] nested]. specialize (reserve bound).
  exists body,src,extra. split; [assumption|]. split; [assumption|]. split; [assumption|].
  split; [assumption|].
  destruct (prologue _ _ _ _ _ _ _ _ _ reserve (proj2 entry) x0 source caller small granted)
    as [t [steps [_ [regs_t [values [_ [represented match_entry]]]]]]].
  exists t. split; [exact (from_words _ _ _ steps [] (proj1 entry))|].
  split; [assumption|]. split; [assumption|]. split; [assumption|].
  intros u out final log x ready fixed frame fit returned.
  destruct (epilogue compact ks n (span compact args body src) base a b s src out final u
    reserve source caller) as [v [ran_v [_ [_ [_ [erased [away [_ back]]]]]]]].
  - intros r hit. apply (W.keep _ _ _ _ (values r hit)).
    intros q near. apply frame. exists r. auto.
  - exact (proj2 ready).
  - exact fixed.
  - exact fit.
  - unfold span. lia.
  - exists v. split; [exact (from_words _ _ _ ran_v [] (proj1 ready))|].
    split; [assumption|]. split; [assumption|]. now apply back.
Qed.

Local Open Scope N_scope.

Definition probe base r code :=
  match P.run code (P.F.base + P.F.extent code) 16 (W.sample base) with
  | Some (_,t) => Some (P.bank t 5, P.B.little_endian (P.memory t) (W.slot base r) 8,
                         P.tags t (W.slot base r / 8))
  | None => None
  end.

(* The last copy temporary moves from slot 81 to slot 45 after compaction
   when the caller saves the full window. A stale load must not use the
   old slot. Clearing a different slot leaves the capability intact. *)
Example controls :
  let original := row 82 (place false 81 - window) in
  let compact := row 46 (place true 81 - window) in
  let pointer := C.Data 256 258 264 2 in
  let save r := [move 31 true;store r false true;error 7] in
  let get r := [load r true;clear r] in
  let success := Some (pointer,Some 0,C.Unknown) in
  W.offset original = 1296 /\ W.offset compact = 720 /\
  probe C.stack original (save original ++ get original) = success /\
  probe (C.top-736) compact (save compact ++ get compact) = success /\
  probe (C.top-720) compact (save compact ++ get compact) = None /\
  probe C.stack compact (save compact ++ get original) = None /\
  probe C.stack compact (save compact ++ [clear compact] ++ get compact) = None /\
  probe C.stack compact (save compact ++ [load compact true;clear original]) =
    Some (pointer,Some (P.packed pointer),pointer) /\
  probe C.stack compact (save compact ++ [load compact false]) =
    Some (C.Scalar (P.packed pointer),Some (P.packed pointer),pointer) /\
  probe C.stack compact [move 8 false;store compact false false;error 31;load compact false;clear compact] =
    Some (C.Scalar (2^64-1),Some 0,C.Unknown) /\
  probe C.stack compact [error 31] = Some (C.Scalar 31,None,C.Unknown) /\
  let test ret := both (fun _ => ([],IRFailExit 31,ret)) (IRCall 0 [1%nat] 2) in
  test 81%nat = true /\ test 82%nat = false /\
  both (fun _ => ([],IRNop,0%nat)) (IRCall 0 (repeat 1%nat 25) 2) = false /\
  both (fun _ => ([],IRFailExit 32,0%nat)) (IRCall 0 [] 2) = false.
Proof. vm_compute. repeat split. Qed.

End StageOverflow.
