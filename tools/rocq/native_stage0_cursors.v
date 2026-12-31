(* SPDX-License-Identifier: Apache-2.0 *)
(* Protect the return link and overflow cursor around a [direct call](native_stage0_link.v#invoke).
   c2 points just above both tagged words during the call. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_bank native_stage0_machine native_stage0_window native_stage0_overflow
  native_stage0_arguments native_stage0_activation native_stage0_link packet_steps.
Import ListNotations StageBank StageMachine PacketBlock.
Local Open Scope N_scope.

Module StageCursors.
Import StageActivation StageLink.

Definition guard n child pos := pos + N.of_nat (bill n child).
Definition high n child pos := guard n child pos + 16.
Definition room n child pos := O.reserved n child pos /\ high n child pos <= C.top.
Definition stride n child := N.of_nat (Nat.min window n + (child-window) + 1).
Definition step (up : bool) r i :=
  0x1105b + r * 128 + (if up then 16*i else 4096 - 16*i) * 2^20.
Definition store (zero second : bool) :=
  if zero then if second then 0xfe013c23 else 0xfe013823
  else if second then 0xfe614c23 else 0xfe114823.
Definition load (second : bool) := if second then 0xff81230f else 0xff01208f.
Definition pushes := [store false false;store false true].
Definition pops := [load false;load true;store true false;store true true].
Definition before n child :=
  step true 2 (stride n child) :: pushes ++ [step false 6 (stride 0 child)].
Definition after n child := pops ++ [step false 2 (stride n child)].
Definition indices := map N.of_nat (List.seq 1 83).
Definition table := map (fun i => (step true 2 i,step false 6 i,step false 2 i)) indices.

Lemma steps n child : (child <= 82)%nat ->
  1 <= stride n child <= 83 /\ 16 * stride n child = N.of_nat (bill n child) + 16.
Proof. unfold stride,bill,saved,overflow,window. lia. Qed.

Lemma root pos : C.stack <= pos <= C.top -> P.valid (W.root pos) = true.
Proof.
  intro inside. unfold W.root,P.valid.
  rewrite (proj2 (N.leb_le _ _) (proj1 inside)),(proj2 (N.leb_le _ _) (proj2 inside)).
  rewrite (proj2 (N.ltb_lt pos (2^36)) ltac:(unfold C.top,C.stack in *; lia)). reflexivity.
Qed.

Lemma subtract pos size :
  size <= pos <= C.top -> C.advance pos (2^64-size) = pos-size.
Proof.
  intro H. unfold C.advance.
  replace (pos + (2^64-size)) with (pos-size + 1 * 2^64) by (unfold C.top,C.stack in *; lia).
  rewrite N.Div0.mod_add. apply N.mod_small. unfold C.top,C.stack in *. lia.
Qed.

Definition decoded up r i :=
  let w := step up r i in
  (N.land w 0x707f =? 0x105b) && (P.F.bits w 7 5 =? r) && (P.F.bits w 15 5 =? 2) &&
  (P.F.bits w 0 7 =? 0x5b) && negb (w =? 0x03c4805b) && negb (w =? 0x700e7) && negb (w =? 0x8067) &&
  (C.signed 12 (P.F.bits w 20 12) =? if up then 16*i else 2^64-16*i).

Lemma advance (up : bool) r i s pos dest :
  1 <= i <= 83 -> (r = 2 \/ r = 6) -> P.bank s 2 = W.root pos ->
  C.stack <= pos <= C.top -> C.stack <= dest <= C.top ->
  (if up then pos + 16*i = dest else dest + 16*i = pos) ->
  exists es, P.execute s (step up r i) = Some (es,assign s r (W.root dest)).
Proof.
  intros range reg sp here there offset.
  assert (shape : decoded up r i = true).
  { assert (all : forallb (decoded up r) indices = true)
      by (destruct reg as [->| ->],up; vm_compute; reflexivity).
    rewrite forallb_forall in all. apply all. unfold indices. apply in_map_iff.
    exists (N.to_nat i). rewrite in_seq. lia. }
  unfold decoded in shape. rewrite !andb_true_iff,!N.eqb_eq,!negb_true_iff in shape.
  destruct shape as [[[[[[[form rd] rs] op] special] sentry] back] signed].
  unfold P.execute. rewrite form,op,rd,rs,special,sentry,back,sp.
  change (exists es, P.write s (P.pc s + 4) (P.returns s) r
     (P.compute (step up r i) (W.root pos) (P.bank s (F.bits (step up r i) 20 5))) =
     Some (es,assign s r (W.root dest))).
  unfold P.compute. rewrite form,signed.
  assert (target : C.advance pos (if up then 16*i else 2^64-16*i) = dest).
  { destruct up.
    - unfold C.advance. rewrite offset. apply N.mod_small. unfold C.top,C.stack in *. lia.
    - rewrite subtract by lia. lia. }
  cbn [W.root P.cursor]. rewrite target.
  change (exists es, P.write s (P.pc s + 4) (P.returns s) r (W.root dest) = Some (es,assign s r (W.root dest))).
  unfold P.write. rewrite (root _ there). destruct reg as [->| ->]; eexists; reflexivity.
Qed.

Definition reg (second : bool) := if second then 6 else 1.
Definition addr q (second : bool) := if second then q + 8 else q.

Lemma decode q s zero second :
  C.stack <= q -> q + 16 <= C.top -> P.bank s 2 = W.root (q + 16) ->
  P.execute s (store zero second) =
    W.storing s (addr q second) (P.bank s (W.source zero (reg second))) (negb zero) /\
  P.execute s (load second) = W.loading s (addr q second) (reg second) true.
Proof.
  intros low high sp.
  assert (x : C.advance (q+16) (2^64-16) = q) by (rewrite subtract by lia; lia).
  assert (y : C.advance (q+16) (2^64-8) = q+8) by (rewrite subtract by lia; lia).
  destruct second,zero; split;
    match goal with |- P.execute _ ?w = ?rhs =>
      change (P.transfer s w (F.bits w 7 5) (P.bank s (F.bits w 20 5)) (P.bank s 2) = rhs)
    end; rewrite sp; unfold addr; rewrite <- y at 1 || rewrite <- x at 2; reflexivity.
Qed.

Definition zone q := C.stack <= q /\ q mod 16 = 0 /\ q + 16 <= C.top.
Lemma safe q second : zone q ->
  addr q second mod 8 = 0 /\ W.allowed (addr q second) = true /\ (addr q second =? P.host) = false.
Proof.
  intros [lo [aligned hi]].
  assert (div : q mod 8 = 0).
  { pose proof (N.div_mod q 16 ltac:(discriminate)).
    replace q with ((2*(q/16))*8) at 1 by lia. apply N.Div0.mod_mul. }
  assert (aligned' : addr q second mod 8 = 0).
  { unfold addr. destruct second; [replace 8 with (1*8) at 1 by reflexivity; now rewrite N.Div0.mod_add|assumption]. }
  split; [assumption|]. unfold W.allowed. rewrite !andb_true_iff,!N.leb_le,!N.eqb_eq,N.eqb_neq.
  unfold addr,P.host,C.stack in *. destruct second; lia.
Qed.

Definition apart q s t := forall a, a < q \/ q + 16 <= a -> W.unchanged s t a.

Lemma spill q s zero second :
  zone q -> P.stopped s = false -> P.bank s 2 = W.root (q+16) ->
  let v := P.bank s (W.source zero (reg second)) in
  P.valid v = true -> W.tagged v = negb zero ->
  exists t, Block [store zero second] s t /\ P.stopped t = false /\
    P.bank t = P.bank s /\ P.returns t = P.returns s /\
    W.stored t (addr q second) v /\
    forall a, a < addr q second \/ addr q second + 8 <= a -> W.unchanged s t a.
Proof.
  intros R live sp v ok cap.
  destruct (safe _ second R) as [align [check away]].
  destruct R as [lo [_ hi]].
  pose proof (proj1 (decode q s zero second lo hi sp)) as code. rewrite <- cap in code.
  rewrite <- (N.add_0_r (addr q second)) in align,check,away,code.
  destruct (W.spill_value (addr q second) s 8 v (store zero second) align check away live ok code)
    as [t [run [ready [regs [held rest]]]]].
  exists t. split; [assumption|]. split; [assumption|]. split; [assumption|]. split.
  - exact (proj1 (StageLink.preserve _ _ _ run ltac:(destruct zero,second; reflexivity))).
  - split.
    + change (W.stored t (addr q second + 0) v) in held. now rewrite N.add_0_r in held.
    + intros a outside. apply rest. intros [r [[<-|[]] near]].
      change (addr q second + 0 <= a < addr q second + 0 + 8) in near. lia.
Qed.

Definition record q t a b := W.stored t q a /\ W.stored t (q+8) b.

Theorem pair q s zero a b :
  zone q -> P.stopped s = false -> P.bank s 2 = W.root (q+16) ->
  P.bank s (W.source zero 1) = a -> P.bank s (W.source zero 6) = b ->
  P.valid a = true -> P.valid b = true -> W.tagged a = negb zero -> W.tagged b = negb zero ->
  exists t, Block [store zero false;store zero true] s t /\ P.stopped t = false /\
    P.bank t = P.bank s /\ P.returns t = P.returns s /\ record q t a b /\ apart q s t.
Proof.
  intros R live sp link fp valid_a valid_b cap_a cap_b.
  pose proof (spill q s zero false R live sp) as first. cbn [reg addr] in first.
  rewrite link in first. destruct (first valid_a cap_a) as [t [one [ready [regs [stack [held rest]]]]]].
  pose proof (spill q t zero true R ready (eq_trans (f_equal (fun f : N -> C.Value => f 2) regs) sp)) as second.
  cbn [reg addr] in second. rewrite regs,fp in second.
  destruct (second valid_b cap_b) as [u [two [done [values [balance [held' rest']]]]]].
  exists u. split; [exact (consecutive _ _ _ _ _ one two)|].
  split; [assumption|]. split; [assumption|]. split; [congruence|]. split.
  - split; [|assumption]. apply (W.keep _ _ _ _ held). intros j near. apply rest'. lia.
  - intros j away. destruct (rest' j ltac:(lia)) as [bytes tags].
    unfold W.unchanged. rewrite bytes,tags. apply rest. lia.
Qed.

Lemma area n child pos : room n child pos -> zone (guard n child pos).
Proof.
  intros [[[low [align enough]] _] hi]. split; [unfold guard; lia|]. split; [|exact hi].
  unfold guard,bill,saved,overflow. rewrite N.Div0.add_mod,align,N.add_0_l.
  change 16 with (N.of_nat 16). rewrite <- Nat2N.inj_mod.
  rewrite <- Nat.mul_add_distr_l,Nat.mul_comm,Nat.Div0.mod_mul. reflexivity.
Qed.

Definition preserved s t := forall r, 8 <= r -> P.bank t r = P.bank s r.

Theorem save n child pos cold link s :
  room n child pos -> C.stack <= cold <= C.top -> link < 2^36 ->
  P.stopped s = false -> A.cursors cold pos s -> P.bank s 1 = C.Link link ->
  exists t, Block (before n child) s t /\ P.stopped t = false /\
    A.cursors (cursor n pos) (high n child pos) t /\
    P.bank t 1 = C.Link link /\ P.returns t = P.returns s /\ preserved s t /\
    record (guard n child pos) t (C.Link link) (W.root cold) /\
    apart (guard n child pos) s t.
Proof.
  intros R fp target ready [x0 [sp bp]] cra.
  pose proof (area _ _ _ R) as zone_ok. destruct R as [[[lo _] [size _]] top].
  destruct (steps n child size) as [small amount]. destruct (steps 0 child size) as [small' amount'].
  assert (bounds : C.stack <= high n child pos <= C.top) by (unfold high,guard in *; lia).
  destruct (advance true 2 _ s pos _ small (or_introl eq_refl) sp ltac:(unfold high,guard in *; lia)
      bounds ltac:(unfold high,guard; lia)) as [es move].
  assert (valid : P.valid (C.Link link) = true) by (apply N.ltb_lt; assumption).
  pose (u := assign s 2 (W.root (high n child pos))).
  destruct (pair (guard n child pos) u false _ _ zone_ok eq_refl eq_refl cra bp valid
    (root _ fp) eq_refl eq_refl) as [v [run [live [regs [stack [held apart']]]]]].
  assert (next : C.stack <= cursor n pos <= C.top) by (unfold cursor,high,guard,bill in *; lia).
  destruct (advance false 6 _ v _ _ small' (or_intror eq_refl)
    (eq_trans (f_equal (fun f : N -> C.Value => f 2) regs) eq_refl) bounds next) as [es' descend].
  - unfold cursor,high,guard,bill in *. change (saved 0) with 0%nat in amount'. lia.
  - exists (assign v 6 (W.root (cursor n pos))). split.
    + econstructor; [assumption|exact move|reflexivity|].
      eapply (consecutive _ _ _ [_] _ run). econstructor; [assumption|exact descend|reflexivity|constructor].
    + split; [reflexivity|]. split.
      * unfold A.cursors. cbn [assign P.bank]. rewrite regs. now repeat split.
      * split; [change (P.bank v 1 = C.Link link); now rewrite regs|].
        split; [exact stack|]. split; [|now split].
        intros r upper. unfold u in regs. cbn [assign P.bank] in *.
        unfold P.replace in *. rewrite regs.
        rewrite (proj2 (N.eqb_neq r 6) ltac:(lia)),(proj2 (N.eqb_neq r 2) ltac:(lia)). reflexivity.
Qed.

Lemma reload q second s v :
  zone q -> P.bank s 2 = W.root (q+16) -> W.stored s (addr q second) v ->
  P.valid v = true -> W.tagged v = true ->
  exists es, P.execute s (load second) = Some (es,assign s (reg second) v).
Proof.
  intros R sp stored ok cap.
  destruct (safe q second R) as [_ [allowed _]]. destruct R as [lo [_ hi]].
  rewrite (proj2 (decode q s false second lo hi sp)).
  pose proof (W.fill_value s _ (reg second) v ltac:(destruct second; discriminate) allowed stored ok) as read.
  rewrite cap in read. eauto.
Qed.

Theorem restore n child pos cold link s :
  room n child pos -> C.stack <= cold <= C.top -> link < 2^36 ->
  P.stopped s = false -> P.bank s 0 = C.Scalar 0 -> P.bank s 2 = W.root (high n child pos) ->
  record (guard n child pos) s (C.Link link) (W.root cold) ->
  exists t, Block (after n child) s t /\ P.stopped t = false /\
    A.cursors cold pos t /\ P.bank t 1 = C.Link link /\ P.returns t = P.returns s /\
    preserved s t /\ record (guard n child pos) t (C.Scalar 0) (C.Scalar 0) /\
    apart (guard n child pos) s t.
Proof.
  intros R fp target ready x0 sp [first second].
  pose proof (area _ _ _ R) as zone_ok. destruct R as [[[lo _] [size _]] top].
  destruct (steps n child size) as [small amount].
  assert (valid : P.valid (C.Link link) = true) by (apply N.ltb_lt; assumption).
  destruct (reload _ false s _ zone_ok sp first valid eq_refl) as [es load_a].
  pose (u := assign s 1 (C.Link link)).
  destruct (reload _ true u _ zone_ok sp second (root _ fp) eq_refl) as [es' load_b].
  pose (v := assign u 6 (W.root cold)).
  destruct (pair _ v true _ _ zone_ok eq_refl sp x0 x0 eq_refl eq_refl eq_refl eq_refl)
    as [w [wipe [live [regs [stack [held apart']]]]]].
  assert (bounds : C.stack <= high n child pos <= C.top) by (unfold high,guard in *; lia).
  destruct (advance false 2 _ w _ pos small (or_introl eq_refl)
    (eq_trans (f_equal (fun f : N -> C.Value => f 2) regs) sp) bounds
      ltac:(unfold high,guard in *; lia) ltac:(unfold high,guard; lia)) as [es'' move].
  exists (assign w 2 (W.root pos)). split.
  - econstructor; [assumption|exact load_a|reflexivity|].
    econstructor; [reflexivity|exact load_b|reflexivity|].
    eapply (consecutive _ _ _ [_] _ wipe). econstructor; [assumption|exact move|reflexivity|constructor].
  - split; [reflexivity|]. split.
    + unfold A.cursors. cbn [assign P.bank]. rewrite regs. now repeat split.
    + split; [change (P.bank w 1 = C.Link link); now rewrite regs|].
      split; [exact stack|]. split; [|now split].
      intros r upper. unfold v,u in regs. cbn [assign P.bank] in *.
      unfold P.replace in *. rewrite regs.
      rewrite (proj2 (N.eqb_neq r 2) ltac:(lia)),(proj2 (N.eqb_neq r 6) ltac:(lia)),
        (proj2 (N.eqb_neq r 1) ltac:(lia)). reflexivity.
Qed.

Definition sample :=
  P.machine F.base (fun r => if r =? 2 then W.root (C.stack + 16)
    else if r =? 1 then C.Link F.base else if r =? 6 then W.root C.stack else C.Scalar 0)
    [] (fun _ => C.Unknown) [F.base] false.
Definition observe code :=
  match P.run code (F.base + 40) 12 sample with
  | None => None
  | Some (log,t) =>
    let q := guard 24 82 (C.stack+16) in
    let residue := fun a => (P.B.little_endian (P.memory t) a 8,P.tags t (a/8)) in
    Some (length log,P.returns t,P.bank t 1,P.bank t 2,P.bank t 6,residue q,residue (q+8))
  end.
Definition example suffix := before 24 82 ++ [0x1c000ef] ++ suffix ++ [0;0x313;ret].

Example controls :
  let post := after 24 82 in
  let zero := (Some 0,C.Unknown) in
  observe (example post) = Some (12%nat,[F.base],C.Link F.base,W.root (C.stack+16),
    W.root C.stack,zero,zero) /\
  observe (example (0xff81208f :: tl post)) <> observe (example post) /\
  observe (example (0xff013083 :: tl post)) <> observe (example post) /\
  observe (example (firstn 3 post ++ [0x13;step false 2 83])) <> observe (example post) /\
  observe (example (firstn 4 post ++ [step false 2 82])) <> observe (example post).
Proof. vm_compute. repeat split; discriminate. Qed.

(* At depth three the two inner links are distinct. The leaf changes
   c6 before returning. Each pop must read its own pair before scrubbing. *)
Definition site n child := before n child ++ [0x1c000ef] ++ after n child ++ [ret].
Definition tower := site 24 82 ++ site 82 24 ++ site 24 3 ++ [0x313;ret].
Definition trace stop fuel :=
  match P.run tower (F.base + stop) fuel sample with
  | None => None
  | Some (log,t) =>
    let residue := fun off =>
      let a := C.stack + off in (P.B.little_endian (P.memory t) a 8,P.tags t (a/8)) in
    Some (length log,P.returns t,P.bank t 1,P.bank t 2,P.bank t 6,
      map residue [1328;1336;1728;1736;2128;2136])
  end.

Example nested :
  let base := F.base in
  let stack := C.stack in
  let word := fun v => (Some (P.packed v),v) in
  let zero := (Some 0,C.Unknown) in
  trace 132 15 = Some (15%nat,[base+108;base+64;base+20;base],C.Link (base+108),
    W.root (stack+2144),W.root (stack+2128),
    map word [C.Link base;W.root stack;C.Link (base+20);W.root (stack+400);
      C.Link (base+64);W.root (stack+1728)]) /\
  trace 84 28 = Some (28%nat,[base+20;base],C.Link (base+20),W.root (stack+1344),
    W.root (stack+400),[word (C.Link base);word (W.root stack);zero;zero;zero;zero]) /\
  trace 40 34 = Some (34%nat,[base],C.Link base,W.root (stack+16),W.root stack,repeat zero 6) /\
  trace 40 33 = None.
Proof. vm_compute. repeat split. Qed.

End StageCursors.
