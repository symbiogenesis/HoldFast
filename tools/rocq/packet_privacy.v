(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool NArith.NArith Lia.
Require Import packet_steps packet_execution packet_view packet_consumer packet_history_claim.
Import ListNotations.

Module PacketPrivacy.
Import PacketSteps PacketConsumer.
Local Open Scope N_scope.

(* The code, public registers and payload bytes are fixed. All other bytes
   may change, even from initialized to absent. No tag is public. *)
Definition same_bytes lo hi m m' :=
  forall q, lo <= q < hi -> B.last_write m q = B.last_write m' q.

Definition install m saved s :=
  machine (pc s) (bank s) m saved (returns s) (stopped s).

Definition transport m saved (r : Result) :=
  option_map (fun pair => (fst pair, install m saved (snd pair))) r.

Lemma range_read lo hi m m' :
  same_bytes lo hi m m' -> forall width addr,
    lo <= addr -> addr + N.of_nat width <= hi ->
    B.little_endian m addr width = B.little_endian m' addr width.
Proof.
  intros equal width. induction width as [|k ih]; intros addr low high; [reflexivity|].
  cbn [B.little_endian]. rewrite equal, ih by lia. reflexivity.
Qed.

Section Step.
Context (lo hi : N) (s : Machine) (m : B.Stores) (saved : N -> C.Value).
Context (safe : confined lo hi s) (equal : same_bytes lo hi (memory s) m).

Lemma written next stack rd v :
  write (install m saved s) next stack rd v = transport m saved (write s next stack rd v).
Proof. unfold write. destruct (valid v), (rd =? 0); reflexivity. Qed.

Lemma scalar rd addr width :
  lo <= addr -> addr + width <= hi ->
  read (install m saved s) rd addr width false = transport m saved (read s rd addr width false).
Proof.
  intros low high. unfold read. cbn [install memory].
  rewrite (range_read _ _ _ _ equal) by (rewrite ?N2Nat.id; assumption).
  destruct (B.little_endian m _ _) as [bits|]; [|reflexivity].
  unfold loaded. cbn [install pc returns]. rewrite written.
  destruct (write s _ _ _ _) as [[changes t]|]; reflexivity.
Qed.

Lemma transfer_equal w rd src base : limited lo hi base ->
  transfer (install m saved s) w rd src base = transport m saved (transfer s w rd src base).
Proof.
  destruct base as [| |l pos h perm| | |]; intro grant; try reflexivity.
  destruct grant as [low [_ [high mask]]].
  unfold transfer. cbv zeta. destruct (_ && _) eqn:allowed; [|reflexivity].
  destruct (F.bits w 0 7 =? 0x23).
  - destruct mask as [->| ->]; rewrite !andb_true_iff in allowed;
      destruct allowed as [[_ denied] _]; discriminate.
  - destruct (F.bits w 0 7 =? 0x0f).
    + destruct mask as [->| ->]; apply andb_true_iff in allowed as [_ denied]; discriminate.
    + match goal with |- (if ?b then _ else _) = _ => destruct b end; [|reflexivity].
      rewrite !andb_true_iff, !N.leb_le in allowed. apply scalar; lia.
Qed.

Lemma branch_equal w x y :
  branch (install m saved s) w x y = transport m saved (branch s w x y).
Proof.
  destruct x, y; try reflexivity.
  unfold branch. match goal with |- (match ?b with Some _ => _ | _ => _ end) = _ =>
    destruct b end; reflexivity.
Qed.

Theorem instruction w :
  execute (install m saved s) w = transport m saved (execute s w).
Proof.
  unfold execute. cbv zeta. cbn [install bank pc returns].
  destruct (existsb _ _); [apply transfer_equal, safe|].
  destruct (F.bits w 0 7 =? 0x63); [apply branch_equal|].
  destruct (F.bits w 0 7 =? 0x6f).
  - destruct (F.bits w 7 5 =? 1); [apply written|].
    destruct (F.bits w 7 5 =? 0); reflexivity.
  - destruct (w =? 0x700e7).
    + destruct (bank s _); first [reflexivity |apply written].
    + destruct (w =? 0x8067).
      * destruct (bank s _); try reflexivity. destruct (returns s); [reflexivity|].
        destruct (_ =? _); reflexivity.
      * destruct (F.bits w 0 7 =? 0x37); [apply written|].
        destruct (F.bits w 0 7 =? 0x17); [apply written|].
        destruct (w =? 0x03c4805b); [|apply written].
        destruct (bank s _); try reflexivity. destruct (_ =? _); reflexivity.
Qed.
End Step.

Theorem replay lo hi text s log t :
  Steps text s log t -> confined lo hi s ->
  forall m saved, same_bytes lo hi (memory s) m ->
  Steps text (install m saved s) log (install m saved t).
Proof.
  intro path. induction path as [s|s w changes u tail v active fetched step rest ih];
    intros safe m saved equal.
  - constructor.
  - destruct (PacketConsumer.instruction _ _ _ safe w _ _ step) as [next [bytes _]].
    change (Steps text (install m saved s)
      (retired (pc (install m saved s)) w changes :: tail) (install m saved v)).
    eapply More with (t := install m saved u);
      [exact active|exact fetched| |apply ih; [exact next|now rewrite bytes]].
    now rewrite (instruction _ _ _ _ _ safe equal), step.
Qed.

(* Each prefix exposes the same PC, register and load results. The next
   step also agrees, including failure on a bad address or instruction. *)
Definition private_run lo hi s :=
  forall m saved, same_bytes lo hi (memory s) m ->
  forall text log,
    ((exists t, Steps text s log t) <-> (exists t, Steps text (install m saved s) log t)) /\
    forall t, Steps text s log t ->
      Steps text (install m saved s) log (install m saved t) /\
      forall w, execute (install m saved t) w = transport m saved (execute t w).

Theorem indistinguishable lo hi s : confined lo hi s -> private_run lo hi s.
Proof.
  intros safe m saved equal text log. split.
  - split; intros [t path].
    + eexists. exact (replay _ _ _ _ _ _ path safe m saved equal).
    + assert (rev : same_bytes lo hi (memory (install m saved s)) (memory s)).
      { intros q inside. symmetry. now apply equal. }
      pose proof (replay lo hi _ _ _ _ path safe (memory s) (tags s) rev) as back.
      exists (install (memory s) (tags s) t). now destruct s.
  - intros t path. split; [now apply (replay lo hi)|].
    destruct (confinement _ _ _ _ _ _ path safe) as [last [mem _]].
    intro w. apply (instruction lo hi); [exact last|now rewrite mem].
Qed.

Definition privacy code execute i log a m es :=
  exists p d pkt rows s,
    PacketExecution.agrees i true log a m es p /\
    PacketExecution.H.H.prepare a m = Some (d, pkt) /\
    PacketHistoryClaim.postcondition execute a m d pkt (memory (PacketExecution.returned p)) /\
    Steps code (PacketView.caller p) rows s /\
    let inp := PacketExecution.H.H.snapshot a m d pkt in
    let '(lo,hi) := extent a d inp in
    PacketView.reads s a d inp /\
    forall index, private_run lo hi (isolated s index).

Theorem handoff code execute i log a m es :
  protected code execute i log a m es -> privacy code execute i log a m es.
Proof.
  intros [p [d [pkt [rows [s [match_run [prep [post [path claim]]]]]]]]].
  exists p, d, pkt, rows, s. split; [exact match_run|]. split; [exact prep|].
  split; [exact post|]. split; [exact path|]. cbv zeta in claim |- *.
  destruct (extent _ _ _) as [lo hi]. destruct claim as [view prefixes].
  split; [exact view|]. intro index. apply indistinguishable.
  exact (proj1 (prefixes [] index [] _ (Done _ _))).
Qed.
End PacketPrivacy.
