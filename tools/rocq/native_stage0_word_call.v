(* SPDX-License-Identifier: Apache-2.0 *)
(* Connect each of the four [WriteU32 sites](native_stage0_word.v#caller)
   to a logical shift, an overflow slot and a byte store. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_trace native_stage0_guard native_stage0_bank
  native_stage0_machine native_stage0_realization native_stage0_window native_stage0_return
  native_stage0_overflow native_stage0_arguments native_stage0_destination native_stage0_activation
  native_stage0_link native_stage0_cursors native_stage0_invoke native_stage0_low_byte
  native_stage0_low_call native_stage0_relocations native_stage0_word packet_steps.
Import NativeStage0IR StageBank StageMachine ListNotations PacketBlock.
Local Open Scope N_scope.

Module StageWordCall.
Import StageActivation StageLink StageWord.
Module Call := StageLowCall.
Module K := StageCursors.
Module R := StageRealization.
Module H := StageReturn.

Definition arg j := match j with O => 2%nat | _ => (24 + 2*j)%nat end.
Definition dst j := match j with O => 24%nat | _ => (23 + 2*j)%nat end.
Definition srli j := 0x55293 + (8*N.of_nat j)*2^20.
Definition prepare j :=
  match j with O => [] | _ => [srli j;D.word (arg j) false] end.
Definition load j := A.load 5 (N.of_nat (dst j)) false.
Definition inc := 0x229403db.
Definition sb j := 0x538023 + N.of_nat j * 2^7.
Definition publish j := [load j;inc;sb j].

Ltac cases j := destruct j as [|[|[|[|j]]]]; [| | | |lia].

Lemma shift s x j :
  (j < 4)%nat -> x < 2^32 -> P.bank s 10 = C.Scalar x ->
  P.execute s (srli j) =
    Some ([P.Register 5 0 (value x j)],PacketBlock.assign s 5 (C.Scalar (value x j))) /\
  P.valid (C.Scalar (value x j)) = true.
Proof.
  intros bound width input.
  assert (ok : P.valid (C.Scalar (value x j)) = true).
  { apply N.ltb_lt. unfold value. rewrite N.shiftr_div_pow2.
    pose proof (N.Div0.div_le_upper_bound x (2^(8*N.of_nat j)) x
      ltac:(assert (2^(8*N.of_nat j) <> 0) by (apply N.pow_nonzero; discriminate); nia)).
    lia. }
  split; [|exact ok].
  cases j; match goal with |- P.execute _ ?w = ?rhs =>
    change (P.write s (P.pc s+4) (P.returns s) 5
      (P.compute w (P.bank s 10) (P.bank s (F.bits w 20 5))) = rhs);
    rewrite input;
    match type of ok with P.valid ?v = _ =>
      change (P.write s (P.pc s+4) (P.returns s) 5 v = rhs)
    end; unfold P.write; rewrite ok; reflexivity
  end.
Qed.

Lemma reload s cold f j v :
  O.reserved 0 31 cold -> O.represents 0 31 cold f s ->
  P.bank s 6 = W.root cold -> (j < 4)%nat -> fetch f (dst j) = VInt v ->
  exists e, P.execute s (load j) = Some (e,PacketBlock.assign s 5 (C.Scalar v)).
Proof.
  intros room rep base bound result.
  assert (in_range : (window <= dst j < 31)%nat) by (cases j; unfold dst,window; lia).
  destruct (rep _ in_range) as [stored valid]. rewrite result in stored,valid.
  destruct (O.checked 0 31 cold _ room (O.location 0 _ _ in_range)) as [address [allowed _]].
  assert (decode : P.execute s (load j) =
      W.loading s (C.advance cold (W.offset (O.row 0 (dst j-window)))) 5 false).
  { cases j; match goal with |- P.execute _ ?w = ?rhs =>
      change (P.transfer s w 5 (P.bank s (F.bits w 20 5)) (P.bank s 6) = rhs);
      rewrite base; reflexivity
    end. }
  rewrite decode,address. eexists. exact (W.fill_value _ _ 5 _ ltac:(discriminate) allowed stored valid).
Qed.

Lemma increment s lo hi off :
  P.bank s 8 = C.Data lo lo hi 6 -> P.bank s 9 = C.Scalar off ->
  P.valid (C.Data lo (lo+off) hi 6) = true -> lo+off < 2^36 ->
  exists e, P.execute s inc = Some (e,PacketBlock.assign s 7 (C.Data lo (lo+off) hi 6)).
Proof.
  intros cap index valid bound.
  change (exists e, P.write s (P.pc s+4) (P.returns s) 7
    (P.compute inc (P.bank s 8) (P.bank s 9)) =
    Some (e,PacketBlock.assign s 7 (C.Data lo (lo+off) hi 6))).
  rewrite cap,index.
  change (exists e, P.write s (P.pc s+4) (P.returns s) 7
    (C.Data lo (C.advance lo off) hi 6) = Some (e,PacketBlock.assign s 7 (C.Data lo (lo+off) hi 6))).
  unfold C.advance. rewrite N.mod_small by lia. unfold P.write. rewrite valid. now eexists.
Qed.

Definition byte_store s q v :=
  P.machine (P.pc s+4) (P.bank s) (C.store_bytes 1 q v (P.memory s))
    (P.replace (P.tags s) (q/8) C.Unknown) (P.returns s) false.

Lemma store s lo hi p j v :
  (j < 4)%nat -> C.stack <= lo -> lo <= p -> p+4 <= hi -> hi <= C.top -> v < 256 ->
  P.bank s 7 = C.Data lo p hi 6 -> P.bank s 5 = C.Scalar v ->
  let q := p+N.of_nat j in
  P.execute s (sb j) = Some ([P.Store q 1 0 v],byte_store s q v).
Proof.
  intros bound start low space top fits cap bits q.
  assert (decode : P.execute s (sb j) =
    if (lo <=? C.advance p (N.of_nat j)) && (C.advance p (N.of_nat j) + 1 <=? hi) &&
       (C.advance p (N.of_nat j) mod 1 =? 0) && true && true
    then if P.valid (C.Scalar v) && true &&
      (((C.stack <=? C.advance p (N.of_nat j)) && (C.advance p (N.of_nat j)+1 <=? C.top)) ||
       ((C.advance p (N.of_nat j) =? P.host) && false && (v =? 1)))
    then P.store_value s (C.advance p (N.of_nat j)) 1 (C.Scalar v) else None else None).
  { cases j; match goal with |- P.execute _ ?w = ?rhs =>
      change (P.transfer s w (F.bits w 7 5) (P.bank s 5) (P.bank s 7) = rhs);
      rewrite cap,bits; reflexivity
    end. }
  assert (here : C.advance p (N.of_nat j) = q)
    by (unfold C.advance,q; apply N.mod_small; unfold C.top,C.stack in top; lia).
  assert (away : (q =? P.host) = false) by (apply N.eqb_neq; unfold q,P.host,C.stack in *; lia).
  assert (valid : P.valid (C.Scalar v) = true) by (apply N.ltb_lt; lia).
  rewrite decode,here,N.mod_1_r,valid,away.
  repeat match goal with |- context [?a <=? ?b] => rewrite (proj2 (N.leb_le a b) ltac:(unfold q; lia)) end.
  change (P.store_value s q 1 (C.Scalar v) = Some ([P.Store q 1 0 v],byte_store s q v)).
  unfold P.store_value. cbn [P.packed]. rewrite N.mod_small by exact fits. now rewrite away.
Qed.

Definition same_hot s t := forall r, In r (W.active 31) -> P.bank t r = P.bank s r.
Lemma modes s t : same_hot s t -> Call.modes s -> Call.modes t.
Proof.
  intros kept [loads stores]. split; [rewrite <- loads|rewrite <- stores];
    unfold W.select,W.table; rewrite !map_map;
    apply map_ext_in; intros r hit; cbn [W.choices]; now rewrite kept.
Qed.

Definition stayed cold s t := forall q, q < cold -> W.unchanged s t q.
Lemma earlier cold s t u : stayed cold s t -> stayed cold t u -> stayed cold s u.
Proof.
  intros a b q low. destruct (b q low) as [bytes tags]. unfold W.unchanged.
  rewrite bytes,tags. apply a. assumption.
Qed.

Record job := Job { cold : N; pos : N; parent : N; stack : list N;
                    lo : N; hi : N; off : N; x : N }.

Section Run.
Context (z : job).
Definition address := lo z + off z.
Record valid : Prop := Valid {
  room : K.room 31 7 (pos z);
  region : A.region 31 (cold z) (pos z);
  target : parent z < 2^36;
  start : C.stack <= lo z;
  end_data : hi z <= cold z;
  space : address + 4 <= hi z;
  cursor : P.valid (C.Data (lo z) address (hi z) 6) = true;
  width : x z < 2^32
}.

Record live (s : P.Machine) : Prop := Live {
  running : P.stopped s = false;
  cursors : A.cursors (cold z) (pos z) s;
  link : P.bank s 1 = C.Link (parent z);
  chain : P.returns s = stack z;
  tags : Call.modes s;
  buffer : P.bank s 8 = C.Data (lo z) (lo z) (hi z) 6;
  index : P.bank s 9 = C.Scalar (off z);
  input : P.bank s 10 = C.Scalar (x z)
}.

Lemma again s t :
  live s -> same_hot s t -> P.stopped t = false -> A.cursors (cold z) (pos z) t ->
  P.bank t 1 = C.Link (parent z) -> P.returns t = P.returns s -> live t.
Proof.
  intros [a b c d e f g h] hot active ptr ra continued.
  constructor; try assumption; [congruence|exact (modes _ _ hot e)| | |];
    rewrite hot; try assumption; apply W.live; change (N.of_nat (Nat.min window 31)) with 24; lia.
Qed.

Lemma scratch s f r v :
  live s -> D.represented 31 (cold z) f s -> r = 5 \/ r = 7 ->
  live (PacketBlock.assign s r v) /\ D.represented 31 (cold z) f (PacketBlock.assign s r v).
Proof.
  intros active [regs' spill] which.
  assert (kept : same_hot s (PacketBlock.assign s r v)).
  { intros k hit. apply W.live in hit. cbn [PacketBlock.assign P.bank]. unfold P.replace.
    rewrite (proj2 (N.eqb_neq k r) ltac:(lia)). reflexivity. }
  split.
  - apply (again _ _ active kept); [reflexivity| | |reflexivity];
      destruct which as [->| ->]; [exact (cursors _ active)|exact (cursors _ active)|
        exact (link _ active)|exact (link _ active)].
  - split; [|exact spill]. intros k hit. rewrite kept by assumption. now apply regs'.
Qed.

Lemma prepare_arg s f j :
  valid -> live s -> D.represented 31 (cold z) f s -> (j < 4)%nat ->
  exists t g, Block (prepare j) s t /\ live t /\ D.represented 31 (cold z) g t /\
    fetch g (arg j) = VInt (value (x z) j) /\ stayed (cold z) s t.
Proof.
  intros ok active rep bound.
  destruct j as [|i].
  - exists s,f. split; [constructor|]. split; [exact active|]. split; [exact rep|]. split.
    + pose proof (proj1 (proj1 rep 10 ltac:(apply W.live; change (8 <= 10 < 8 + 24); lia))) as eq.
      rewrite (input _ active) in eq. apply (f_equal H.logical) in eq.
      rewrite H.inverse in eq by (destruct (proj1 rep 10 ltac:(apply W.live; change (8 <= 10 < 8 + 24); lia)) as [e v]; now rewrite <- e).
      exact (eq_sym eq).
    + intros q _. now split.
  - pose (j := Datatypes.S i). pose (v := value (x z) j).
    destruct (shift _ _ j bound (width ok) (input _ active)) as [step small].
    pose (u := PacketBlock.assign s 5 (C.Scalar v)).
    destruct (scratch s f 5 (C.Scalar v) active rep (or_introl eq_refl)) as [ready data].
    assert (limit : (window <= arg j < 31)%nat) by (unfold j,arg,window; lia).
    destruct (D.writeback 31 (cold z) f (arg j) (VInt v) u (proj1 (region ok)) data
      (proj2 (proj2 (cursors _ ready))) (proj2 limit) eq_refl (conj eq_refl small))
      as [t [store' [running' [rep' away]]]].
    change (Block [D.word (arg j) false] u t) in store'.
    assert (ordinary_store : forallb ordinary [D.word (arg j) false] = true).
    { unfold j. destruct i as [|[|[|i]]]; [reflexivity|reflexivity|reflexivity|lia]. }
    destruct (preserve _ _ _ store' ordinary_store) as [cont fixed].
    exists t,(StageBank.assign f (arg j) (VInt v)). split.
    + eapply Next; [exact (running _ active)|exact step|reflexivity|exact store'].
    + split.
      * refine (again u t ready _ running' _ _ cont).
        -- intros r hit. unfold u. rewrite (proj1 (proj1 rep' _ hit)),(proj1 (proj1 data _ hit)).
           unfold StageBank.assign. rewrite (proj2 (Nat.ltb_ge _ _) (proj1 limit)). reflexivity.
        -- unfold A.cursors. rewrite (fixed 0 (or_introl eq_refl)),(fixed 2 (or_intror eq_refl)),
             (fixed 6 (or_intror eq_refl)). exact (cursors _ ready).
        -- rewrite (fixed 1 (or_intror eq_refl)). exact (link _ ready).
      * split; [exact rep'|]. split.
        -- rewrite update. unfold upd_reg. now rewrite Nat.eqb_refl.
        -- intros q low. apply away. intros [r [_ near]]. unfold W.slot in near. lia.
Qed.

Definition site j := StageRelocations.site 9 j.
Definition leaf := StageRelocations.entry 8.

Theorem linked s f j text w :
  valid -> live s -> D.represented 31 (cold z) f s -> (j < 4)%nat ->
  fetch f (arg j) = VInt (value (x z) j) ->
  P.pc s = site j - 140 ->
  located text (site j - 140) (Call.left (arg j)) -> P.fetch text (site j) = Some w ->
  direct (site j) leaf w = true -> located text leaf L.routine ->
  located text (site j+4) (Call.right (dst j)) ->
  exists t g log, P.Steps text s log t /\
    map P.word log = Call.left (arg j) ++ [w] ++ L.routine ++ Call.right (dst j) /\
    length log = 95%nat /\ P.pc t = site j + 224 /\
    live t /\ D.represented 31 (cold z) g t /\ fetch g (dst j) = VInt (byte (x z) j) /\
    stayed (cold z) s t /\ K.record (K.guard 31 7 (pos z)) t (C.Scalar 0) (C.Scalar 0) /\
    W.erased (pos z) (W.active 31) t.
Proof.
  intros ok active rep bound arg_value start_pc before word jumps code after.
  pose (a := mkState (fun _ => 0) (fetch f) (init_frame_slots []) (fun _ => false)).
  pose (b := Machine (st_mem a) f empty (st_loans a)).
  assert (same : R.same false [] 31 a b).
  { split; [reflexivity|]. split; [reflexivity|]. split; [intros i _; reflexivity|apply zero]. }
  assert (src : (arg j < 31)%nat) by (cases j; unfold arg; lia).
  assert (des : (24 <= dst j < 31)%nat) by (cases j; unfold dst; lia).
  destruct (Call.select false b a [] (arg j) (dst j) s (value (x z) j)
    (tags _ active) same src (proj2 des) arg_value) as [left right].
  pose proof (Call.dispatch allow 0 (fun _ => ([],L.body,6%nat)) false (pos z) (cold z)
    [] a b (arg j) (dst j) (value (x z) j) s text w leaf (parent z) eq_refl src (proj2 des)
    arg_value (room ok) (region ok) same rep (running _ active) (cursors _ active)
    (link _ active) (target ok)) as dispatch.
  assert (pc : P.pc s + 140 = site j)
    by (rewrite start_pc; unfold site,StageRelocations.site; lia).
  cbn zeta in dispatch. rewrite pc,start_pc,left,right in dispatch.
  destruct (dispatch before word jumps code after) as
    [_ [t [[[out final] seen] [log [steps [trace [count [arrived [back [ready [apart [ra
      [ptr [cleared [erased [matches represented]]]]]]]]]]]]]]]].
  destruct matches as [_ [[_ [_ [agree _]]] _]].
  change (R.agrees false 31 (upd_reg (fetch f) (dst j) (VInt (byte (x z) j))) (regs final)) in agree.
  exists t,(regs final),log. split; [assumption|]. split; [exact trace|]. split; [assumption|]. split; [assumption|].
  split.
  - refine (again s t active _ ready ptr ra back). intros r hit.
    rewrite (proj1 (proj1 represented r hit)),(proj1 (proj1 rep r hit)).
    apply W.live in hit. change (8 <= r < 8+24) in hit.
    set (i := (N.to_nat r - 8)%nat).
    assert (small : (i < window)%nat) by (unfold i,window; lia).
    specialize (agree i ltac:(change (i < 31)%nat; unfold window in small; lia)).
    unfold upd_reg in agree. change (place false i) with i in agree.
    rewrite (proj2 (Nat.eqb_neq i (dst j)) ltac:(unfold window in small; lia)) in agree.
    unfold fetch in agree. rewrite (proj2 (Nat.ltb_lt _ _) small) in agree.
    replace (8+i)%nat with (N.to_nat r) in agree by (unfold i; lia).
    change (H.physical (hard (regs final) (N.to_nat r)) = H.physical (hard f (N.to_nat r))).
    now rewrite agree.
  - split; [exact represented|]. split.
    + specialize (agree (dst j) (proj2 des)). unfold upd_reg in agree. rewrite Nat.eqb_refl in agree.
      exact (eq_sym agree).
    + split; [|now split]. intros q low. apply apart.
      * pose proof (proj2 (region ok)). lia.
      * intros [r [_ near]]. unfold W.slot in near. lia.
Qed.

Definition changed j s t :=
  forall q, q < cold z ->
  let p := address + N.of_nat j in
  P.B.last_write (P.memory t) q = (if p =? q then Some (byte (x z) j) else P.B.last_write (P.memory s) q) /\
  P.tags t (q/8) = (if q/8 =? p/8 then C.Unknown else P.tags s (q/8)).

Lemma publish_byte s f j :
  valid -> live s -> D.represented 31 (cold z) f s -> (j < 4)%nat ->
  fetch f (dst j) = VInt (byte (x z) j) ->
  exists t, Block (publish j) s t /\ live t /\ D.represented 31 (cold z) f t /\ changed j s t.
Proof.
  intros ok active rep bound result.
  pose (v := byte (x z) j). pose (q := address + N.of_nat j).
  assert (small : v < 256) by (apply N.mod_lt; discriminate).
  assert (top : cold z <= C.top) by (destruct (region ok) as [[_ [_ cap]] _]; lia).
  assert (limit : q < cold z) by (unfold q; pose proof (space ok); pose proof (end_data ok); lia).
  destruct (reload _ _ _ j v (proj1 (region ok)) (proj2 rep) (proj2 (proj2 (cursors _ active)))
    bound result) as [read fetched].
  pose (u := PacketBlock.assign s 5 (C.Scalar v)).
  destruct (scratch s f 5 (C.Scalar v) active rep (or_introl eq_refl)) as [loaded rep1].
  destruct (increment u _ _ _ (buffer _ loaded) (index _ loaded) (cursor ok)
    ltac:(unfold q in limit; unfold address in *; unfold C.top,C.stack in top; lia)) as [move moved].
  pose (y := PacketBlock.assign u 7 (C.Data (lo z) address (hi z) 6)).
  destruct (scratch u f 7 (C.Data (lo z) address (hi z) 6) loaded rep1 (or_intror eq_refl)) as [at_index rep2].
  pose proof (store y (lo z) (hi z) address j v bound (start ok) ltac:(unfold address; lia)
    (space ok) ltac:(pose proof (end_data ok); lia) small eq_refl eq_refl) as written.
  pose (t := byte_store y q v).
  exists t. split.
  - eapply Next; [exact (running _ active)|exact fetched|reflexivity|].
    eapply Next; [reflexivity|exact moved|reflexivity|].
    eapply Next; [reflexivity|exact written|reflexivity|constructor].
  - split; [refine (again y t at_index _ eq_refl (cursors _ at_index) (link _ at_index) eq_refl);
      intros r hit; reflexivity|]. split.
    + split; [exact (proj1 rep2)|]. intros i range.
      destruct (proj2 rep2 _ range) as [data valid']. split; [|exact valid'].
      refine (W.keep _ _ _ _ data _). intros a near.
      destruct (O.footprint _ _ _ _ (proj1 (region ok)) (O.location 0 _ _ range))
        as [_ [aligned [low _]]].
      split; [apply PacketBlock.frame; change (N.of_nat 1) with 1; lia|].
      unfold t. cbn [byte_store P.tags]. unfold P.replace.
      assert (different : a/8 <> q/8).
      { intro same. pose proof (N.Div0.div_le_mono _ _ 8 (proj1 near)) as ge.
        rewrite same in ge.
        apply (N.lt_irrefl (q/8)). eapply N.lt_le_trans; [|exact ge].
        apply N.Div0.div_lt_upper_bound.
        pose proof (N.div_mod (W.slot (cold z) (O.row 0 (i-window))) 8 ltac:(discriminate)) as div.
        rewrite aligned,N.add_0_r in div. rewrite <- div. lia. }
      now rewrite (proj2 (N.eqb_neq _ _) different).
    + intros a low. unfold t. cbn [byte_store P.memory P.tags C.store_bytes P.B.last_write].
      unfold P.replace. rewrite N.mod_small by exact small. now split.
Qed.

End Run.
End StageWordCall.
