(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool NArith.NArith Lia.
Require Import packet_steps packet_execution packet_view packet_authored_core packet_history_claim.
Import ListNotations PacketAuthoredCore.

Module PacketConsumer.
Import PacketSteps PacketExecution.
Local Open Scope N_scope.

(* At handoff the [reader](packet_view.v#consumer) gives the client one
   register. Untrusted client code may copy it or change its cursor. *)
Section Restricted.
Context (lo hi : N).

Definition limited v :=
  match v with
  | C.Data l pos h perm =>
      lo <= l /\ l <= pos /\ h <= hi /\ (perm = 2 \/ perm = 0)
  | _ => True
  end.

Definition confined s := forall r, limited (bank s r).

Definition visible e :=
  match e with
  | Load addr width t _ => lo <= addr /\ 0 < width /\ addr + width <= hi /\ t = 0
  | Store _ _ _ _ => False
  | _ => True
  end.

Definition allowed s (result : Result) :=
  forall es t, result = Some (es,t) ->
    confined t /\ memory t = memory s /\ tags t = tags s /\ Forall visible es.

Lemma refused s : allowed s None.
Proof. intros es t. discriminate. Qed.

Lemma masked n : N.land 2 n = 2 \/ N.land 2 n = 0.
Proof. destruct n as [|[[p|p|]|[p|p|]|]]; vm_compute; auto. Qed.

Lemma restrict l pos h perm :
  lo <= l -> h <= hi -> (perm = 2 \/ perm = 0) ->
  valid (C.Data l pos h perm) = true -> limited (C.Data l pos h perm).
Proof.
  intros low high read v. cbn [valid] in v.
  repeat rewrite andb_true_iff in v. cbn [limited]. split; [exact low|].
  split; [apply N.leb_le; tauto|auto].
Qed.

Lemma derived w x y : limited x -> valid (compute w x y) = true -> limited (compute w x y).
Proof.
  destruct x as [|b|l pos h perm|addr|addr|addr]; cbn [compute]; try easy.
  - unfold arithmetic. destruct y; repeat match goal with
    | |- _ -> valid (if ?b then _ else _) = _ -> _ => destruct b; [easy|]
    end; easy.
  - intros [low [cursor [high mask]]].
    repeat match goal with
    | |- valid (if ?b then _ else _) = _ -> _ => destruct b; [first [easy|now apply restrict]|]
    end.
    destruct y; try easy.
    destruct (_ =? _); [now apply restrict |].
    destruct (_ =? _); [now apply restrict |].
    destruct (_ =? _); [apply restrict; [exact low |exact high |destruct mask as [-> | ->]; [apply masked|now right]]|].
    destruct (_ && _) eqn:fits; [|easy]. rewrite andb_true_iff, N.leb_le in fits.
    apply restrict; [lia|lia|assumption].
  - destruct (_ =? _); [easy|]. destruct (_ =? _); easy.
  - destruct (_ || _); easy.
  - destruct (_ || _); easy.
Qed.

Section One.
Context (s : Machine) (safe : confined s).

Lemma written next stack rd v :
  (valid v = true -> limited v) -> allowed s (write s next stack rd v).
Proof.
  unfold write. destruct (valid v) eqn:ok; [|intros; apply refused].
  intros grant. destruct (rd =? 0); intros es t eq; injection eq as <- <-.
  - split; [exact safe |repeat split; constructor].
  - split; [|repeat split; repeat constructor].
    intro r. cbn [bank]. unfold replace. destruct (_ =? _); [now apply grant |apply safe].
Qed.

Lemma reading rd addr width :
  lo <= addr -> 0 < width -> addr + width <= hi ->
  allowed s (read s rd addr width false).
Proof.
  intros low size high. unfold read. destruct (B.little_endian _ _ _) as [bits|]; [|apply refused].
  unfold loaded. pose proof (written (pc s + 4) (returns s) rd
    (C.Scalar (if width =? 4 then C.signed 32 bits else bits)) (fun _ => I)) as result.
  destruct (write _ _ _ _ _) as [[changes u]|] eqn:step; [|apply refused].
  intros es t eq. injection eq as <- <-. destruct (result changes u eq_refl) as [ok [mem [saved later]]].
  repeat split; try assumption. constructor; [cbn [visible tag]; auto |exact later].
Qed.

Lemma access w rd src base : limited base -> allowed s (transfer s w rd src base).
Proof.
  destruct base as [| |l pos h perm| | |]; intros permit; try apply refused.
  destruct permit as [low [_ [high mask]]].
  unfold transfer. cbv zeta. destruct (_ && _) eqn:access; [|apply refused].
  destruct (F.bits w 0 7 =? 0x23).
  - destruct mask as [->| ->]; rewrite !andb_true_iff in access;
      destruct access as [[_ denied] _]; discriminate.
  - destruct (F.bits w 0 7 =? 0x0f).
    + destruct mask as [->| ->]; apply andb_true_iff in access as [_ denied]; discriminate.
    + match goal with |- allowed _ (if ?b then _ else _) => destruct b end; [|apply refused].
      repeat rewrite andb_true_iff in access. repeat rewrite N.leb_le in access.
      apply reading; [lia| |lia].
      destruct (F.bits w 12 3 =? 2); [lia|]. destruct (F.bits w 12 3 =? 3); lia.
Qed.

Lemma direct es t : bank t = bank s -> memory t = memory s -> tags t = tags s ->
  Forall visible es -> allowed s (Some (es,t)).
Proof.
  intros regs mem saved quiet events u eq. injection eq as <- <-.
  split; [unfold confined; rewrite regs; exact safe |auto].
Qed.

Lemma jump_ok next : allowed s (Some ([], jump s next)).
Proof. apply direct; constructor. Qed.

Lemma control w x y : allowed s (branch s w x y).
Proof.
  unfold branch. destruct x, y; try apply refused.
  match goal with |- allowed _ (match ?b with Some _ => _ | _ => _ end) => destruct b end;
    [apply jump_ok |apply refused].
Qed.

Theorem instruction w : allowed s (execute s w).
Proof.
  pose proof (safe (F.bits w 15 5)) as grant.
  unfold execute. cbv zeta.
  destruct (existsb _ _); [now apply access|].
  destruct (F.bits w 0 7 =? 0x63); [apply control|].
  destruct (F.bits w 0 7 =? 0x6f).
  - destruct (F.bits w 7 5 =? 1); [apply written; easy|].
    destruct (F.bits w 7 5 =? 0); [apply jump_ok|apply refused].
  - destruct (w =? 0x700e7).
    + destruct (bank s _); try apply refused. apply written. easy.
    + destruct (w =? 0x8067).
      * destruct (bank s _); try apply refused. destruct (returns s); [apply refused|].
        destruct (_ =? _); [apply direct; constructor |apply refused].
      * destruct (F.bits w 0 7 =? 0x37); [apply written; easy |].
        destruct (F.bits w 0 7 =? 0x17); [apply written; easy |].
        destruct (w =? 0x03c4805b); [|apply written; now apply derived].
        destruct (bank s _); try apply refused. destruct (_ =? _); [|apply refused].
        apply direct; repeat constructor.
Qed.
End One.

Theorem confinement text s log t :
  Steps text s log t -> confined s ->
  confined t /\ memory t = memory s /\ tags t = tags s /\ Forall (fun row => Forall visible (effects row)) log.
Proof.
  intros trace. induction trace as [s|s w changes t tail u running word step rest ih]; intro safe.
  - repeat split; [assumption |constructor].
  - destruct (instruction s safe w changes t step) as [next [mem [saved quiet]]].
    destruct (ih next) as [last [bytes [final later]]]. rewrite <- mem, <- saved.
    split; [exact last|]. split; [exact bytes|]. split; [exact final|]. now constructor.
Qed.
End Restricted.

Definition isolated s index :=
  machine F.base
    (fun r => if r =? 14 then bank s 14 else if r =? 9 then C.Scalar index
              else if r =? 0 then C.Scalar 0 else C.Unknown)
    (memory s) (tags s) [] false.

Definition extent a d inp :=
  match classifier_exit inp with
  | ExitAccepted (S k) =>
      let start := PacketView.payload a d in (start, start + N.of_nat (S k))
  | _ => (0, 0)
  end.

Definition protected code execute i log a m es :=
  exists p d pkt rows s,
    agrees i true log a m es p /\
    H.H.prepare a m = Some (d, pkt) /\
    PacketHistoryClaim.postcondition execute a m d pkt (memory (returned p)) /\
    Steps code (PacketView.caller p) rows s /\
    let inp := H.H.snapshot a m d pkt in
    let '(lo,hi) := extent a d inp in
    PacketView.reads s a d inp /\
    forall text index observations t, Steps text (isolated s index) observations t ->
      confined lo hi t /\ memory t = memory s /\ tags t = tags s /\
      Forall (fun row => Forall (visible lo hi) (effects row)) observations.

Lemma starts s a d inp :
  PacketView.reads s a d inp ->
  let '(lo, hi) := extent a d inp in forall index, confined lo hi (isolated s index).
Proof.
  intro grant. destruct (extent a d inp) as [lo hi] eqn:bounds. intro index.
  intro r. cbn [isolated bank].
  destruct (r =? 14); [|destruct (r =? 9); [exact I|destruct (r =? 0); exact I]].
  unfold extent in bounds. unfold PacketView.reads in grant.
  destruct (classifier_exit inp) as [| | | |[|k]]; try (rewrite grant; exact I).
  injection bounds as <- <-. rewrite (proj1 grant). cbn [limited]. auto using N.le_refl.
Qed.

Theorem handoff code execute i log a m es :
  PacketView.consumer code execute i log a m es ->
  protected code execute i log a m es.
Proof.
  intros [p [d [pkt [rows [s [matching [prep [post [trace [quiet grant]]]]]]]]]].
  exists p, d, pkt, rows, s. split; [exact matching|]. split; [exact prep|].
  split; [exact post|]. split; [exact trace|]. cbv zeta.
  remember (H.H.snapshot a m d pkt) as inp.
  destruct (extent a d inp) as [lo hi] eqn:bounds. split; [exact grant|].
  intros text index observations t run.
  apply (confinement lo hi _ _ _ _ run).
  pose proof (starts _ _ _ _ grant) as initial. now rewrite bounds in initial.
Qed.
End PacketConsumer.
