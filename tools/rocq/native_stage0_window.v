(* SPDX-License-Identifier: Apache-2.0 *)
(* Select actual save and restore words for the [register bank](native_stage0_bank.v).
   The [instruction model](packet_steps.v#execute) transfers eight bytes
   per saved value. The upper half of each sixteen-byte reservation is
   padding. The caller supplies c2 and a mode for each live register. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_bank packet_steps.
Import ListNotations NativeStage0IR PacketSteps PacketBlock.

Module StageWindow.
Local Open Scope N_scope.

Definition active n := map N.of_nat (seq 8 (Nat.min StageBank.window n)).
Definition offset r := 16 * (r - 8).
Definition slot base r := base + offset r.
Definition root base := C.Data C.stack base C.top 254.
Definition tagged v := match v with C.Scalar _ => false | _ => true end.
Definition source (zero : bool) r := if zero then 0 else r.
Definition write_word zero r (cap : bool) :=
  (if cap then 0x4023 else 0x3023) + 2 * 2^15 + source zero r * 2^20 +
    (offset r mod 32) * 2^7 + (offset r / 32) * 2^25.
Definition store := write_word false.
Definition clear r := write_word true r false.
Definition load r (cap : bool) :=
  (if cap then 0x200f else 0x3003) + 2 * 2^15 + r * 2^7 + offset r * 2^20.

Definition reserved n base := C.stack <= base /\ base mod 16 = 0 /\
  base + N.of_nat (StageBank.saved n) <= C.top.

Lemma live n r : In r (active n) <-> 8 <= r < 8 + N.of_nat (Nat.min StageBank.window n).
Proof.
  unfold active. rewrite in_map_iff. split.
  - intros [i [<- member]]. apply in_seq in member. lia.
  - intro H. exists (N.to_nat r). rewrite in_seq. lia.
Qed.

Theorem footprint n base r : reserved n base -> In r (active n) ->
  In r (active 24) /\ slot base r mod 8 = 0 /\
  base <= slot base r /\ slot base r + 16 <= base + N.of_nat (StageBank.saved n).
Proof.
  intros [_ [align _]] H. apply live in H.
  split; [apply live; unfold StageBank.window in *; lia|].
  unfold slot,offset,StageBank.saved. split; [|lia].
  replace (16 * (r - 8)) with ((2 * (r - 8)) * 8) by lia. rewrite N.Div0.mod_add.
  pose proof (N.div_mod base 16 ltac:(discriminate)).
  replace base with ((2 * (base / 16)) * 8) at 1 by lia. apply N.Div0.mod_mul.
Qed.

Definition allowed q := (C.stack <=? q) && (q+8 <=? C.top) && (q mod 8 =? 0).
Definition storing s q v (cap : bool) :=
  if allowed q && true && (negb cap || true) then
    if valid v && (tag v =? (if cap then 1 else 0)) &&
      (((C.stack <=? q) && (q+8 <=? C.top)) ||
         ((q =? host) && (negb cap) && (packed v =? 1)))
    then store_value s q 8 v else None
  else None.
Definition loading s q r (cap : bool) :=
  if allowed q && true && (negb cap || true)
  then if (C.stack <=? q) && (q+8 <=? C.top) then read s r q 8 cap else None
  else None.

Lemma decode_store s base r cap zero : In r (active 24) -> bank s 2 = root base ->
  execute s (write_word zero r cap) = storing s (C.advance base (offset r)) (bank s (source zero r)) cap.
Proof.
  intros member sp. do 24 (destruct member as [<-|member]; [destruct zero,cap;
    match goal with |- execute _ ?w = ?rhs =>
      change (transfer s w (F.bits w 7 5) (bank s (F.bits w 20 5)) (bank s 2) = rhs)
    end; rewrite sp; reflexivity|]). contradiction.
Qed.

Lemma decode_load s base r cap : In r (active 24) -> bank s 2 = root base ->
  execute s (load r cap) = loading s (C.advance base (offset r)) r cap.
Proof.
  intros member sp. do 24 (destruct member as [<-|member]; [destruct cap;
    match goal with |- execute _ ?w = ?rhs =>
      change (transfer s w (F.bits w 7 5) (bank s (F.bits w 20 5)) (bank s 2) = rhs)
    end; rewrite sp; reflexivity|]). contradiction.
Qed.

Lemma checked n base r : reserved n base -> In r (active n) ->
  C.advance base (offset r) = slot base r /\
  allowed (slot base r) = true /\ (slot base r =? host) = false.
Proof.
  intros R H. destruct (footprint _ _ _ R H) as [_ [aligned [above below]]].
  destruct R as [lo [_ hi]]. split.
  - unfold C.advance. apply N.mod_small. unfold slot in *. unfold C.top,C.stack in *. lia.
  - split.
    + unfold allowed. rewrite !andb_true_iff, !N.leb_le, N.eqb_eq. lia.
    + apply N.eqb_neq. unfold host,C.stack in *. lia.
Qed.

Definition marker v := if tagged v then v else C.Unknown.
Definition stored s q v :=
  B.little_endian (memory s) q 8 = Some (packed v) /\ tags s (q/8) = marker v.
Definition unchanged s t q :=
  B.last_write (memory t) q = B.last_write (memory s) q /\
  tags t (q/8) = tags s (q/8).
Definition touches base rs q := exists r, In r rs /\ slot base r <= q < slot base r + 8.
Definition outside base rs s t := forall q, ~ touches base rs q -> unchanged s t q.

Lemma keep s t q v : stored s q v ->
  (forall a, q <= a < q + 8 -> unchanged s t a) -> stored t q v.
Proof.
  intros [bytes sentinel] same. split.
  - rewrite <- bytes. apply read_frame. intros a near. apply same. exact near.
  - rewrite <- sentinel. apply same. lia.
Qed.

Lemma granule q a : q mod 8 = 0 -> a / 8 = q / 8 -> q <= a < q + 8.
Proof.
  intros E same. pose proof (N.div_mod q 8 ltac:(discriminate)).
  pose proof (N.div_mod a 8 ltac:(discriminate)) as divided. rewrite same in divided.
  pose proof (N.mod_lt a 8 ltac:(discriminate)). rewrite E,N.add_0_r in H. rewrite <- H in divided.
  remember (a mod 8) as k. lia.
Qed.

Lemma spill_value base s r v w :
  slot base r mod 8 = 0 -> allowed (slot base r) = true -> (slot base r =? host) = false ->
  stopped s = false -> valid v = true ->
  execute s w = storing s (slot base r) v (tagged v) ->
  exists t, Block [w] s t /\ stopped t = false /\ bank t = bank s /\
    stored t (slot base r) v /\ outside base [r] s t.
Proof.
  intros align guard away live ok decoded.
  pose (q := slot base r). fold q in decoded,guard,away,align |- *.
  pose proof (packed_fits _ ok) as bound.
  pose (t := machine (pc s + 4) (bank s) (C.store_bytes 8 q (packed v) (memory s))
    (replace (tags s) (q/8) (marker v)) (returns s) false).
  exists t. split.
  - apply (Next s _ [Store q 8 (tag v) (packed v)] t); [assumption| |reflexivity|constructor].
    rewrite decoded. unfold storing. rewrite guard.
    unfold allowed in guard. apply andb_true_iff in guard as [range _]. rewrite range,ok.
    assert (mode : tag v = (if tagged v then 1 else 0)) by (destruct v; reflexivity).
    rewrite mode,N.eqb_refl,orb_true_r. unfold store_value.
    rewrite N.mod_small by exact bound. rewrite away. unfold t,marker. destruct v; reflexivity.
  - split; [reflexivity|]. split; [reflexivity|]. split.
    + split; [apply round_bytes; exact bound|unfold t; cbn [tags]; unfold replace; now rewrite N.eqb_refl].
    + intros a apart. assert (a < q \/ q + 8 <= a).
      { destruct (N.lt_ge_cases a q), (N.lt_ge_cases a (q+8)); try lia.
        exfalso. apply apart. exists r. split; [now left|fold q; lia]. }
      split; [apply frame; assumption|]. unfold t. cbn [tags]. unfold replace.
      destruct (N.eqb_spec (a/8) (q/8)) as [same|]; [pose proof (granule _ _ align same); lia|reflexivity].
Qed.

Lemma spill n base s r v zero : reserved n base -> In r (active n) ->
  stopped s = false -> bank s 2 = root base -> bank s (source zero r) = v -> valid v = true ->
  exists t, Block [write_word zero r (tagged v)] s t /\ stopped t = false /\ bank t = bank s /\
    stored t (slot base r) v /\ outside base [r] s t.
Proof.
  intros R H running sp value ok.
  destruct (footprint _ _ _ R H) as [member [align _]].
  destruct (checked _ _ _ R H) as [addr [guard away]].
  apply spill_value; try assumption.
  now rewrite (decode_store _ base), addr, value by assumption.
Qed.

Lemma fill_value s q r v : r <> 0 -> allowed q = true -> stored s q v -> valid v = true ->
  loading s q r (tagged v) =
    Some ([Load q 8 (tag v) (packed v); Register r (tag v) (packed v)], assign s r v).
Proof.
  intros dest guard [bytes marker_ok] ok.
  unfold loading. rewrite guard,orb_true_r.
  unfold allowed in guard. apply andb_true_iff in guard as [range _]. rewrite range.
  cbn [andb]. unfold read. change (N.to_nat 8) with 8%nat. rewrite bytes,marker_ok.
  transitivity (loaded s r q 8 (packed v) v).
  - destruct v; [discriminate|reflexivity| | | |]; unfold marker,tagged;
      cbn [tag]; repeat rewrite N.eqb_refl; reflexivity.
  - unfold loaded,write. rewrite ok, (proj2 (N.eqb_neq r 0) dest). reflexivity.
Qed.

Lemma fill n base s r v : reserved n base -> In r (active n) ->
  bank s 2 = root base -> stored s (slot base r) v -> valid v = true ->
  execute s (load r (tagged v)) =
    Some ([Load (slot base r) 8 (tag v) (packed v); Register r (tag v) (packed v)], assign s r v).
Proof.
  intros R H sp bytes ok.
  destruct (footprint _ _ _ R H) as [member _].
  destruct (checked _ _ _ R H) as [addr [guard _]].
  rewrite (decode_load _ base), addr by assumption. apply fill_value; try assumption.
  apply live in H. lia.
Qed.

Definition writes zero values rs := map (fun r => write_word zero r (tagged (values (source zero r)))) rs.
Definition stores := writes false.
Definition loads values rs := map (fun r => load r (tagged (values r))) rs.
Definition saved base rs values t := forall r, In r rs -> stored t (slot base r) (values r).

Theorem save n base s rs zero :
  reserved n base -> incl rs (active n) -> stopped s = false -> bank s 2 = root base ->
  (forall r, In r rs -> valid (bank s (source zero r)) = true) ->
  exists t, Block (writes zero (bank s) rs) s t /\ stopped t = false /\ bank t = bank s /\
    saved base rs (fun r => bank s (source zero r)) t /\ outside base rs s t.
Proof.
  revert s. induction rs as [|r rs ih]; intros s R inc running sp ok.
  - exists s. split; [constructor|]. split; [exact running|]. split; [reflexivity|].
    split; [intros k h; inversion h|intros q _; now split].
  - pose proof (inc _ (in_eq _ _)) as member.
    destruct (spill n base s r _ zero R member running sp eq_refl (ok _ (in_eq _ _)))
      as [t [step [ready [regs [here away]]]]].
    destruct (ih t R (fun k h => inc k (or_intror h)) ready) as [u [tail [done [same [kept far]]]]].
    + now rewrite regs.
    + rewrite regs. intros k h. apply ok. now right.
    + rewrite regs in tail,same,kept. exists u. split.
      * change (Block ([write_word zero r (tagged (bank s (source zero r)))] ++ writes zero (bank s) rs) s u).
        eapply consecutive; eassumption.
      * split; [exact done|]. split; [exact same|]. split.
        -- intros k [<-|included]; [|now apply kept].
           destruct (in_dec N.eq_dec r rs); [now apply kept|].
           apply (keep _ _ _ _ here). intros a within. apply far.
           intros [j [belongs collides]]. pose proof (inc _ (or_intror belongs)) as live_j.
           apply live in member,live_j. unfold slot,offset in *.
           assert (j = r) by lia. congruence.
        -- intros q disjoint.
           destruct (far q) as [bytes tags_ok].
           { intros [k [hit near]]. apply disjoint. exists k. split; [now right|exact near]. }
           unfold unchanged. rewrite bytes,tags_ok. apply away.
           intros [k [[<-|[]] near]]. apply disjoint. exists r. split; [now left|exact near].
Qed.

Theorem restore n base s rs values :
  reserved n base -> incl rs (active n) -> stopped s = false -> bank s 2 = root base ->
  (forall r, In r rs -> valid (values r) = true) -> saved base rs values s ->
  exists t, Block (loads values rs) s t /\ sets rs values s t.
Proof.
  intros R inc ready sp ok held.
  apply (sweep _ values (fun t => bank t 2 = root base /\ saved base rs values t));
    [assumption|now split| |].
  - intros t r [stack records] member. eexists.
    apply (fill n base); [assumption|now apply inc|assumption|now apply records|now apply ok].
  - intros t r [stack records] member. split; [|exact records].
    cbn [assign bank]. unfold replace. apply inc,live in member.
    destruct (N.eqb_spec 2 r); [lia|exact stack].
Qed.

Definition erased base rs t := saved base rs (fun _ => C.Scalar 0) t.
Definition scrub rs := map clear rs.

Theorem cleanup n base s : reserved n base -> stopped s = false ->
  bank s 2 = root base -> bank s 0 = C.Scalar 0 ->
  exists t, Block (scrub (active n)) s t /\ stopped t = false /\ bank t = bank s /\
    erased base (active n) t /\ outside base (active n) s t.
Proof.
  intros R running sp fixed.
  destruct (save n base s _ true R (incl_refl _) running sp) as [t [steps [ready [same [done far]]]]].
  - intros r _. cbn [source]. now rewrite fixed.
  - unfold writes in steps. cbn [source] in steps. rewrite fixed in steps.
    exists t. split; [exact steps|]. split; [assumption|]. split; [assumption|].
    split; [|assumption]. intros r hit. specialize (done _ hit). cbn [source] in done.
    now rewrite fixed in done.
Qed.

Definition intact base rs t u := forall q, touches base rs q -> unchanged t u q.
Definition entry base s := pc s = F.base /\ stopped s = false /\ bank s 2 = root base.

Theorem across_call n base s :
  reserved n base -> entry base s -> (forall r, In r (active n) -> valid (bank s r) = true) ->
  exists t, ran (stores (bank s) (active n)) s t /\ bank t = bank s /\
    outside base (active n) s t /\ saved base (active n) (bank s) t /\
    forall u, entry base u -> intact base (active n) t u ->
    exists v, ran (loads (bank s) (active n)) u v /\ sets (active n) (bank s) u v /\
      (bank u 0 = C.Scalar 0 ->
       exists w, ran (loads (bank s) (active n) ++ scrub (active n)) u w /\
         bank w = bank v /\ erased base (active n) w /\ outside base (active n) u w).
Proof.
  intros R [start [running sp]] ok.
  destruct (save n base s _ false R (incl_refl _) running sp ok) as [t [steps [_ [same [records far]]]]].
  exists t. split; [exact (from_words _ _ _ steps [] start)|].
  split; [assumption|]. split; [assumption|]. split; [assumption|].
  intros u [again [ready base_ok]] unchanged_bytes.
  destruct (restore n base u _ _ R (incl_refl _) ready base_ok ok) as [v [loaded result]].
  - intros r member. apply (keep _ _ _ _ (records r member)).
    intros a within. apply unchanged_bytes. exists r. auto.
  - exists v. split; [exact (from_words _ _ _ loaded [] again)|]. split; [exact result|].
    intro fixed. destruct result as [running_v [mem [markers [_ others]]]].
    destruct (cleanup n base v R running_v) as [w [wipe [_ [same_regs [cleared apart]]]]].
    + rewrite others; [assumption|rewrite live; lia].
    + rewrite others; [assumption|rewrite live; lia].
    + exists w. split; [exact (from_words _ _ _ (consecutive _ _ _ _ _ loaded wipe) [] again)|].
      split; [assumption|]. split; [assumption|]. intros q far_q.
      specialize (apart _ far_q). unfold unchanged in apart. now rewrite mem,markers in apart.
Qed.

(* A compact table contains all five words for each live register.
   Selection is by the entry value even after callee code clobbers it. *)
Definition choices r := (r,store r false,store r true,load r false,load r true,clear r).
Definition table n := map choices (active n).
Definition select (fill : bool) (values : N -> C.Value) (rows : list (N*N*N*N*N*N)) :=
  map (fun '(reg,sd,sc,ld,lc,_) =>
    if fill then if tagged (values reg) then lc else ld
    else if tagged (values reg) then sc else sd) rows.

Theorem selection n regs :
  select false regs (table n) = stores regs (active n) /\
  select true regs (table n) = loads regs (active n) /\
  length (table n) = Nat.min StageBank.window n /\
  (16 * length (table n) = StageBank.saved n)%nat.
Proof.
  unfold select,stores,writes,loads,table,store. rewrite !map_map,length_map.
  split; [apply map_ext; intro r; cbn [choices source store]; now destruct (tagged (regs r))|].
  split; [apply map_ext; intro r; cbn [choices source store]; now destruct (tagged (regs r))|].
  unfold active,StageBank.saved. rewrite length_map,length_seq. auto.
Qed.

Theorem wipe_words n : map snd (table n) = scrub (active n).
Proof. unfold table,scrub. rewrite map_map. reflexivity. Qed.

Definition sample base :=
  machine F.base (fun r => if r =? 2 then root base else
    if r =? 31 then C.Data 256 258 264 2 else if r =? 8 then C.Scalar (2^64 - 1)
    else if r =? 6 then C.Scalar 2 else C.Scalar 0) [] (fun _ => C.Unknown) [] false.
Definition observe base code :=
  match run code (F.base + F.extent code) 8 (sample base) with
  | Some (_,t) => Some (bank t 8, bank t 31)
  | None => None
  end.

Definition residue code :=
  match run code (F.base + F.extent code) 8 (sample C.stack) with
  | Some (_,t) =>
    let q := slot C.stack 31 in
    Some (bank t 31, B.little_endian (memory t) q 8, tags t (q/8))
  | None => None
  end.

(* Clear x8 and c31 before reloading. An equal-byte write to the
   capability slot clears its tag. Padding writes are disjoint. *)
Example controls :
  let pointer := C.Data 256 258 264 2 in
  let before := [store 8 false;store 31 true;0x437;0xfb7] in
  let after := [load 8 false;load 31 true] in
  let repeat_byte := 0x23 + 2*2^15 + 6*2^20 + 16*2^7 + 11*2^25 in
  let saved_values := Some (C.Scalar (2^64 - 1),pointer) in
  observe C.stack (before ++ after) = saved_values /\
  observe (C.top-384) (before ++ after) = saved_values /\
  observe (C.top-368) (before ++ after) = None /\
  observe (C.stack+1) (before ++ after) = None /\
  observe C.stack (before ++ [repeat_byte] ++ after) = None /\
  observe C.stack (before ++ [repeat_byte + 8 * 2^7] ++ after) = saved_values /\
  observe C.stack (before ++ [clear 31] ++ after) = None /\
  observe C.stack (before ++ [clear 30] ++ after) = saved_values /\
  residue (before ++ after ++ [clear 8;clear 31]) =
    Some (pointer,Some 0,C.Unknown) /\
  residue (before ++ after ++ [clear 8;clear 30]) =
    Some (pointer,Some (packed pointer),pointer) /\
  observe C.stack [store 31 false] = None /\
  observe C.stack [store 8 true] = None /\
  observe C.stack (before ++ [load 31 false]) =
    Some (C.Scalar 0, C.Scalar (packed pointer)) /\
  observe C.stack (before ++ [load 8 true]) = None.
Proof. vm_compute. repeat split. Qed.

End StageWindow.
