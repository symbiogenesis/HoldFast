(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool NArith.NArith Arith.PeanoNat Lia.
Require Import packet_steps packet_execution packet_scratch packet_view packet_consumer
  packet_revocation packet_history_claim packet_authored_core sync_core.
Import ListNotations PacketAuthoredCore.

Module PacketOwner.
Import PacketSteps PacketExecution.
Module G := H.H.
Module R := H.R.
Module S := PacketScratch.
Module U := PacketConsumer.
Module V := PacketRevocation.
Local Open Scope N_scope.

(* On the trusted side, recover the private arena and descriptor arguments
   from the original call. The owner reloads the cursor and length, narrows
   its authority and selects a byte. Only the bounded grant is passed on. *)
Definition restore p index flag :=
  machine F.base (fun r => match r with
    | 0 => C.Scalar 0 | 9 => C.Scalar index | 10 | 12 => bank (entry p) r
    | 15 => flag | _ => C.Unknown end)
    (memory (returned p)) (tags (returned p)) [] false.

Definition writer s v :=
  machine F.base (fun r => match r with
    | 0 => C.Scalar 0 | 9 => C.Scalar v | 14 => bank s 14 | _ => C.Unknown end)
    (memory s) (tags s) [] false.

(* sb x9,0(c14) *)
Definition store := 0x970023.

Definition commit s addr v :=
  exists t,
    Steps [store] (writer s v) [retired F.base store [Store addr 1 0 v]] t /\
    memory t = (addr, Some v) :: memory s /\
    tags t = replace (tags s) (addr / 8) C.Unknown.

Lemma write_byte s lo addr hi v :
  C.stack <= lo -> lo <= addr < hi -> hi <= C.top -> v < 256 ->
  bank s 14 = C.Data lo addr hi 6 -> commit s addr v.
Proof.
  intros bottom [low high] top byte cap.
  assert (step : execute (writer s v) store = store_value (writer s v) addr 1 (C.Scalar v)).
  { change (transfer (writer s v) store 0 (C.Scalar v) (bank s 14) =
      store_value (writer s v) addr 1 (C.Scalar v)).
    rewrite cap. unfold transfer. cbv zeta.
    change (C.advance addr (C.signed 12 (0 + 32 * F.bits store 25 7))) with (C.advance addr 0).
    assert (limit : C.top < 2^64) by reflexivity.
    unfold C.advance. rewrite N.add_0_r, N.mod_small by lia.
    change ((if (lo <=? addr) && (addr + 1 <=? hi) && (addr mod 1 =? 0) && true && true then
      if (v <? 2^64) && true && (((C.stack <=? addr) && (addr + 1 <=? C.top)) ||
        ((addr =? host) && false && (v =? 1)))
      then store_value (writer s v) addr 1 (C.Scalar v) else None else None) =
      store_value (writer s v) addr 1 (C.Scalar v)).
    rewrite N.mod_1_r, (proj2 (N.leb_le lo addr) low),
      (proj2 (N.leb_le (addr+1) hi) ltac:(lia)),
      (proj2 (N.ltb_lt v (2^64)) ltac:(lia)), (proj2 (N.leb_le C.stack addr) ltac:(lia)),
      (proj2 (N.leb_le (addr+1) C.top) ltac:(lia)). reflexivity. }
  unfold store_value in step. cbn [packed] in step.
  change (2^(8*1)) with 256 in step. rewrite N.mod_small in step by assumption.
  eexists. split.
  - econstructor; [reflexivity|reflexivity|exact step|constructor].
  - change (N.to_nat 1) with 1%nat. cbn [memory tags writer C.store_bytes].
    now rewrite (N.mod_small _ _ byte).
Qed.

(* bnez x15,done skips all five instructions that recover the grant. *)
Definition lock := 0x79c63.

Lemma deny code p index : length code = 5%nat ->
  let initial := restore p index (C.Scalar 1) in
  exists s, Steps (lock :: code) initial [retired F.base lock []] s /\
    pc s = F.base + F.extent (lock :: code) /\ bank s 14 = C.Unknown /\
    memory s = memory initial /\ tags s = tags initial /\
    forall v, execute (writer s v) store = None.
Proof.
  intros size initial. exists (jump initial (F.base + 24)).
  split.
  - eapply More with (t := jump initial (F.base + 24)); [reflexivity| |reflexivity|constructor].
    change (fetch (lock :: code) F.base = Some lock). reflexivity.
  - unfold F.extent. cbn [length]. rewrite size. repeat split.
Qed.

Definition target code p base len i :=
  let addr := R.at_offset base i in
  match run code (F.base + F.extent code) 8 (restore p (N.of_nat i) (C.Scalar 0)) with
  | Some (rows,s) =>
      S.read_only rows &&
      match bank s 14 with
      | C.Data lo pos hi perm =>
          (lo =? base) && (pos =? addr) && (hi =? base + len) && (perm =? 6)
      | _ => false end
  | None => false end.

Definition ready code p a d :=
  let base := R.start (G.origin a) d in
  let len := Layout.length d in
  (C.stack <=? base) && (base + len <=? C.top) &&
  forallb (target code p base len) (seq 0 (N.to_nat len)).

Definition grant code p a d i s :=
  let base := R.start (G.origin a) d in
  let addr := R.at_offset base i in
  let hi := base + Layout.length d in
  (exists rows, Steps code (restore p (N.of_nat i) (C.Scalar 0)) rows s /\
                pc s = F.base + F.extent code /\ S.read_only rows = true) /\
  bank s 14 = C.Data base addr hi 6 /\
  memory s = memory (returned p) /\ tags s = tags (returned p) /\
  forall v, v < 256 -> commit s addr v.

Lemma select_byte code p a d i :
  ready code p a d = true -> (i < G.count d)%nat -> exists s, grant code p a d i s.
Proof.
  unfold ready, G.count. cbv zeta. rewrite !andb_true_iff, !N.leb_le.
  intros [[low high] all] within. rewrite forallb_forall in all.
  specialize (all i (proj2 (in_seq (N.to_nat (Layout.length d)) 0 i) ltac:(lia))).
  unfold target in all. cbv zeta in all.
  destruct (run _ _ _ _) as [[rows s]|] eqn:ran; [|discriminate].
  rewrite andb_true_iff in all. destruct all as [reads cap].
  destruct (bank s 14) as [| |l pos h perm| | |] eqn:assigned; try discriminate.
  rewrite !andb_true_iff, !N.eqb_eq in cap. destruct cap as [[[-> ->] ->] ->].
  destruct (sound _ _ _ _ _ _ ran) as [path done].
  destruct (S.unchanged _ _ _ _ path reads) as [mem saved].
  exists s. unfold grant. cbv zeta. split; [exists rows; exact (conj path (conj done reads))|].
  split; [exact assigned|]. split; [exact mem|]. split; [exact saved|].
  intros v byte. eapply write_byte; [exact low| |exact high|exact byte|exact assigned].
  unfold R.at_offset. lia.
Qed.

Definition live inp := match classifier_exit inp with ExitAccepted _ => true | _ => false end.

(* The trusted reader retains the status bit even on an empty success.
   It never infers whether the loan is live from the view length. *)
Definition status s := match bank s 15 with
  | C.Scalar 0 => Some false | C.Scalar 1 => Some true | _ => None end.

Definition source_write a d after sig state i v :=
  @R.owner_write (G.bank a d) after (R.start (G.origin a) d) (G.count d) sig state i v.

Definition source_law a d after inp :=
  (live inp = true ->
     (forall sig i v, source_write a d after sig R.Caller.returned i v = None) /\
     (forall sig st, SyncCore.eval_cmd sig st R.Caller.returned (SyncCore.CCloseLoan 2%nat) =
       Some (SyncCore.VUnit, SyncCore.ExitNormal, st, R.Caller.restored, SyncCore.eff_empty))) /\
  (forall sig st, SyncCore.eval_cmd sig st R.Caller.restored (SyncCore.CCloseLoan 2%nat) = None) /\
  @R.reuse (G.bank a d) after (G.origin a) inp R.Caller.restored.

Lemma source execute a m d pkt after :
  PacketHistoryClaim.postcondition execute a m d pkt after ->
  source_law a d after (G.snapshot a m d pkt).
Proof.
  intros [_ post]. cbv zeta in post.
  destruct (execute _ _) as [[result out]|]; [|contradiction].
  destruct post as [exit [_ [_ [_ [_ [loans _]]]]]].
  unfold source_law, live. rewrite <- exit.
  destruct result as [error|[n view]].
  - split; [destruct error as [|[|[|]]]; discriminate|].
    split; [reflexivity|exact loans].
  - destruct loans as [_ [_ [_ [blocked [close reuse]]]]].
    split; [|split; [reflexivity|exact reuse]].
    intro. split; [exact blocked|]. intros sig st. exact (proj1 (close sig st)).
Qed.

Lemma exact_write a m d pkt after :
  @R.reuse (G.bank a d) after (G.origin a) (G.snapshot a m d pkt) R.Caller.restored ->
  forall sig i v, (i < G.count d)%nat -> (v < 256)%nat ->
    source_write a d after sig R.Caller.restored i v =
    Some ((G.address a d i, Some (N.of_nat v)) :: after).
Proof.
  intros reuse sig i v hi hv.
  destruct (reuse sig i v hi hv) as [next [write _]].
  unfold source_write, R.owner_write in *. cbn [G.snapshot pi_dst_len pi_destination] in write.
  unfold G.count. destruct (_ && _); [|discriminate].
  destruct (R.load _ _); [reflexivity |discriminate].
Qed.

Definition available code p a d state :=
  forall i, (i < G.count d)%nat ->
    exists s, grant code p a d i s /\
      restore p (N.of_nat i) (bank state 15) = restore p (N.of_nat i) (C.Scalar 0) /\
      memory s = memory state /\ tags s = tags state /\
      forall sig v, (v < 256)%nat ->
        source_write a d (memory state) sig R.Caller.restored i v =
          Some ((G.address a d i, Some (N.of_nat v)) :: memory s) /\
        commit s (G.address a d i) (N.of_nat v).

Lemma restored code p a m d pkt state :
  ready code p a d = true ->
  @R.reuse (G.bank a d) (memory (returned p)) (G.origin a) (G.snapshot a m d pkt) R.Caller.restored ->
  bank state 15 = C.Scalar 0 -> memory state = memory (returned p) -> tags state = tags (returned p) ->
  available code p a d state.
Proof.
  intros ok reuse flag mem saved i bound.
  destruct (select_byte _ _ _ _ _ ok bound) as [s grants].
  pose proof grants as [_ [_ [same [same_tags store_at]]]].
  exists s. split; [exact grants|]. split; [now rewrite flag|].
  split; [now rewrite mem|]. split; [now rewrite saved|].
  intros sig v byte. split; [rewrite mem, same; exact (exact_write _ _ _ _ _ reuse sig i v bound byte)|].
  apply store_at. lia.
Qed.

Definition blocked code p s :=
  forall index, let initial := restore p index (bank s 15) in
    exists t, Steps (lock :: code) initial [retired F.base lock []] t /\
      pc t = F.base + F.extent (lock :: code) /\ bank t 14 = C.Unknown /\
      memory t = memory initial /\ tags t = tags initial /\
      forall v, execute (writer t v) store = None.

(* The private status bit survives client execution outside the client's
   register bank. On close, the return gate supplies the cleared bank.
   The same returned bytes and tags must support every resumed store. *)
Definition lifecycle code p a d inp s :=
  if live inp then
    blocked code p s /\
    forall text index log t, Steps text (U.isolated s index) log t ->
      (forall w r v base, F.bits w 0 7 = 0x23 -> transfer t w r v (bank t base) = None) /\
      exists closing u, Steps V.wipe (V.gate t) closing u /\ V.revoked t u /\
        available (lock :: code) p a d u
  else available (lock :: code) p a d s.

Definition check reader code i a m :=
  match evaluate i true, G.prepare a m with
  | Some p, Some (d,pkt) =>
    match PacketView.inspect reader p with
    | Some (rows,s) =>
      Nat.eqb (length code) 5 && S.read_only rows &&
      forallb (fun e => match e with H.Read _ _ => true | _ => false end) (transfers rows) &&
      PacketView.checked s a d (G.snapshot a m d pkt) &&
      (match status s with
       | Some flag => Bool.eqb flag (live (G.snapshot a m d pkt))
       | None => false end) &&
      ready (lock :: code) p a d
    | None => false end
  | _,_ => false end.

Lemma checked_reader reader code i a m :
  check reader code i a m = true -> PacketView.accepted reader i a m = true.
Proof.
  unfold check, PacketView.accepted. destruct (evaluate i true) as [p|]; [|discriminate].
  destruct (G.prepare a m) as [[d pkt]|]; [|discriminate].
  destruct (PacketView.inspect reader p) as [[rows s]|]; [|discriminate].
  rewrite !andb_true_iff. tauto.
Qed.

Definition observed reader i p rows s inp :=
  evaluate i true = Some p /\ PacketView.inspect reader p = Some (rows,s) /\
  status s = Some (live inp).

Definition qualified reader code execute i log a m es :=
  exists p d pkt rows s,
    agrees i true log a m es p /\ G.prepare a m = Some (d,pkt) /\
    PacketHistoryClaim.postcondition execute a m d pkt (memory (returned p)) /\
    Steps reader (PacketView.caller p) rows s /\
    memory s = memory (returned p) /\ tags s = tags (returned p) /\
    ready (lock :: code) p a d = true /\
    let inp := G.snapshot a m d pkt in
    observed reader i p rows s inp /\
    PacketView.reads s a d inp /\ source_law a d (memory s) inp /\ lifecycle code p a d inp s.

Lemma flag_correct s b : status s = Some b ->
  bank s 15 = C.Scalar (if b then 1 else 0).
Proof.
  unfold status. destruct (bank s 15) as [|[|[x|x|]]| | | |]; try discriminate;
    injection 1 as <-; reflexivity.
Qed.

Theorem release reader code model execute i log a m es :
  delivered model execute i log a m es ->
  check reader code i a m = true ->
  qualified reader code execute i log a m es.
Proof.
  intros [_ [p [d [pkt [ev [agree [prep post]]]]]]].
  unfold check. rewrite ev, prep. unfold PacketView.inspect.
  destruct (run _ _ _ _) as [[rows s]|] eqn:ran; [|discriminate].
  rewrite !andb_true_iff, Nat.eqb_eq. intros [[[[[size reads] _] view] bit] ready_now].
  destruct (status s) as [flag|] eqn:status_bit; [|discriminate].
  apply Bool.eqb_prop in bit. subst flag. pose proof status_bit as observed_status.
  apply flag_correct in status_bit.
  pose proof (proj1 (sound _ _ _ _ _ _ ran)) as path.
  destruct (S.unchanged _ _ _ _ path reads) as [mem saved].
  cbn [PacketView.caller memory tags] in mem, saved.
  pose proof (PacketView.grants _ _ _ _ view) as grant_view.
  pose proof (source _ _ _ _ _ _ post) as laws.
  exists p, d, pkt, rows, s. split; [exact agree|]. split; [exact prep|].
  split; [exact post|]. split; [exact path|]. split; [exact mem|]. split; [exact saved|].
  split; [exact ready_now|]. cbv zeta. split; [exact (conj ev (conj ran observed_status))|].
  split; [exact grant_view|]. split; [now rewrite mem|].
  destruct laws as [_ [_ reuse]]. unfold lifecycle.
  destruct (live _) eqn:outcome.
  - split; [intro index; rewrite status_bit; exact (deny _ _ _ size)|].
    pose proof (U.starts _ _ _ _ grant_view) as start.
    destruct (U.extent _ _ _) as [lo hi].
    intros text index prefix t trace.
    destruct (V.terminate lo hi s start _ _ _ _ trace) as [bytes [unchanged [refused close]]].
    split; [exact refused|]. destruct close as [closing [u [wipe revoked]]].
    exists closing, u. split; [exact wipe|]. split; [exact revoked|].
    destruct revoked as [empty [kept [retained _]]].
    apply (restored _ _ _ _ _ _ _ ready_now reuse); [apply empty; reflexivity| |].
    + now rewrite kept, bytes.
    + now rewrite retained, unchanged.
  - exact (restored _ _ _ _ _ _ _ ready_now reuse status_bit mem saved).
Qed.
End PacketOwner.
