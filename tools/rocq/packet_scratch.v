(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool NArith.NArith Lia.
Require Import packet_steps packet_execution packet_history packet_publication packet_caller_words.
Import ListNotations.

Module PacketScratch.
Import PacketSteps PacketExecution.
Local Open Scope N_scope.

Definition reflects m es after := A.consistent m es /\ H.effects m es = after.

Lemma loaded_bytes n m addr bits :
  B.little_endian m addr n = Some bits ->
  reflects m (expand H.Read addr n bits) m.
Proof.
  revert addr bits. induction n as [|k ih]; intros addr bits ok; [now split |].
  cbn [B.little_endian] in ok.
  destruct (B.last_write m addr) as [v|] eqn:byte; [|discriminate].
  destruct (B.little_endian m (addr+1) k) as [high|] eqn:hi; [|discriminate].
  destruct (v <? 256) eqn:small; [|discriminate]. injection ok as <-.
  apply N.ltb_lt in small.
  assert (lo : (v + 256*high) mod 256 = v).
  { rewrite N.mul_comm, N.Div0.mod_add. now apply N.mod_small. }
  assert (upper : (v + 256*high) / 256 = high).
  { rewrite N.mul_comm, N.div_add by discriminate. now rewrite N.div_small by assumption. }
  change (reflects m (H.Read addr ((v + 256*high) mod 256) ::
      expand H.Read (addr+1) k ((v + 256*high)/256)) m).
  rewrite lo, upper. destruct (ih _ _ hi) as [consistent result]. now split; [split |].
Qed.

Lemma stored_bytes n m addr bits :
  reflects m (expand H.Write addr n bits) (C.store_bytes n addr bits m).
Proof.
  revert m addr bits. induction n as [|k ih]; intros m addr bits; [now split|].
  exact (ih ((addr, Some (bits mod 256)) :: m) (addr+1) (bits/256)).
Qed.

Definition nonwriting e := match e with Store _ _ _ _ => false | _ => true end.
Definition read_only rows := forallb (fun row => forallb nonwriting (effects row)) rows.

Definition represents s (r : Result) :=
  forall changes t, r = Some (changes,t) ->
    reflects (memory s) (flat_map access changes) (memory t) /\
    (forallb nonwriting changes = true -> memory t = memory s /\ tags t = tags s).

Lemma refused s : represents s None.
Proof. intros changes t. discriminate. Qed.

Lemma written s next stack rd v : represents s (write s next stack rd v).
Proof.
  unfold write. destruct (valid v); [|apply refused].
  destruct (rd =? 0); intros changes t eq; injection eq as <- <-; repeat split.
Qed.

Lemma read_result s rd addr width bits v :
  B.little_endian (memory s) addr (N.to_nat width) = Some bits ->
  represents s (loaded s rd addr width bits v).
Proof.
  intros read. unfold loaded, write. destruct (valid v); [|apply refused].
  destruct (rd =? 0); intros changes t eq; injection eq as <- <-; split; try solve [repeat split];
    cbn [flat_map access memory jump]; rewrite app_nil_r; now apply loaded_bytes.
Qed.

Lemma reading s rd addr width tagged : represents s (read s rd addr width tagged).
Proof.
  unfold read. destruct (B.little_endian _ _ _) as [bits|] eqn:h; [|apply refused].
  destruct tagged; [destruct (_ && _) |]; first [apply refused |now apply read_result].
Qed.

Lemma storing s addr width src : represents s (store_value s addr width src).
Proof.
  intros changes t eq. unfold store_value in eq. injection eq as <- <-. split; [|discriminate].
  cbn [flat_map access memory]. rewrite app_nil_r. apply stored_bytes.
Qed.

Lemma transfer_bytes_in region s w rd src base :
  represents s (transfer_in region s w rd src base).
Proof.
  unfold transfer_in. destruct base; try apply refused.
  cbv zeta. destruct (_ && _); [|apply refused].
  destruct (F.bits w 0 7 =? 0x23).
  - destruct (_ && _); [apply storing|apply refused].
  - destruct (region _ _); [apply reading|apply refused].
Qed.

Lemma transfer_bytes s w rd src base : represents s (transfer s w rd src base).
Proof. exact (transfer_bytes_in (fun a n => (C.stack <=? a) && (a+n <=? C.top)) s w rd src base). Qed.

Lemma branching s w x y : represents s (branch s w x y).
Proof.
  unfold branch. destruct x, y; try apply refused.
  match goal with |- represents _ (match ?b with Some _ => _ | _ => _ end) => destruct b end;
    [|apply refused]. intros changes t eq. injection eq as <- <-. repeat split.
Qed.

Lemma special s next bits : represents s (Some ([Special 28 1 bits], jump s next)).
Proof. intros es t eq. injection eq as <- <-. repeat split. Qed.

Lemma instruction_in region s w : represents s (execute_with (transfer_in region) s w).
Proof.
  unfold execute_with. cbv zeta.
  destruct (existsb _ _); [apply transfer_bytes_in|].
  destruct (F.bits w 0 7 =? 0x63); [apply branching|].
  destruct (F.bits w 0 7 =? 0x6f).
  - destruct (F.bits w 7 5 =? 1); [apply written |].
    destruct (F.bits w 7 5 =? 0); [|apply refused]. intros es t eq. injection eq as <- <-. repeat split.
  - destruct (w =? 0x700e7).
    + destruct (bank s _); first [apply refused |apply written].
    + destruct (w =? 0x8067).
      * destruct (bank s _); try apply refused. destruct (returns s); [apply refused |].
        destruct (_ =? _); [|apply refused]. intros es t eq. injection eq as <- <-. repeat split.
      * destruct (F.bits w 0 7 =? 0x37); [apply written |].
        destruct (F.bits w 0 7 =? 0x17); [apply written |].
        destruct (w =? 0x03c4805b); [|apply written].
        destruct (bank s _); try apply refused. destruct (_ =? _); [|apply refused].
        apply special.
Qed.

Lemma instruction s w : represents s (execute s w).
Proof. exact (instruction_in (fun a n => (C.stack <=? a) && (a+n <=? C.top)) s w). Qed.

Lemma join m first t second u :
  reflects m first t -> reflects t second u -> reflects m (first ++ second) u.
Proof.
  revert m. induction first as [|[addr v|addr v] rest ih]; intros m [reads eq] tail.
  - now rewrite <- eq in tail.
  - destruct reads as [first later]. destruct (ih m (conj later eq) tail) as [ok done].
    now split; [split|].
  - exact (ih ((addr, Some v) :: m) (conj reads eq) tail).
Qed.

Theorem all_transfers text s rows t :
  Steps text s rows t -> reflects (memory s) (transfers rows) (memory t).
Proof.
  intros trace. induction trace as [s|s w changes t tail final running word step path ih].
  - now split.
  - exact (join _ _ _ _ _ (proj1 (instruction _ _ _ _ step)) ih).
Qed.

Theorem unchanged text s rows t :
  Steps text s rows t -> read_only rows = true -> memory t = memory s /\ tags t = tags s.
Proof.
  intros trace. induction trace as [s|s w changes t tail final running word step path ih].
  - now split.
  - cbn [read_only forallb effects]. rewrite andb_true_iff. intros [here later].
    destruct (proj2 (instruction _ _ _ _ step) here) as [mem saved].
    now rewrite <- mem, <- saved; apply ih.
Qed.

Definition outside a q := negb (A.private a (A.address q)).
Definition extra a p := filter (outside a) (transfers (body p)).

Lemma partition a raw :
  A.Shuffle (filter (fun e => A.private a (A.address e)) raw) (filter (outside a) raw) raw.
Proof.
  unfold outside. induction raw as [|e rest ih]; [constructor|].
  cbn [filter]. destruct (A.private a (A.address e)); cbn [negb]; now constructor.
Qed.

(* Recheck starting with only the four argument objects. Even a load
   justified by an older spill in the caller would fail this stronger test. *)
Fixpoint initialized m es :=
  match es with
  | [] => true
  | H.Read q v :: rest => match B.last_write m q with
      | Some b => (b =? v) && initialized m rest
      | None => false end
  | H.Write q v :: rest => initialized ((q, Some v) :: m) rest
  end.

Lemma complete m es : initialized m es = true -> A.consistent m es.
Proof.
  revert m. induction es as [|[q v|q v] rest ih]; intro m; [now constructor | |apply ih].
  cbn [initialized A.consistent]. destruct (B.last_write m q) as [b|]; [|discriminate].
  rewrite andb_true_iff, N.eqb_eq. intros [-> ok]. split; [reflexivity|now apply ih].
Qed.

Definition funded i a m :=
  match evaluate i true with
  | None => false
  | Some p =>
      initialized m (transfers (body p)) &&
      forallb (fun e => (C.top - 560 <=? A.address e) && (A.address e <? C.top)) (extra a p)
  end.

Definition covers i log a m es :=
  exists p, agrees i true log a m es p /\
    A.Shuffle es (extra a p) (transfers (body p)) /\
    A.consistent m (transfers (body p)) /\
    Forall (fun e => H.inside C.stack 16384 (A.address e) = true /\ A.foreign_event a e) (extra a p) /\
    Forall (fun e => C.stack + 256 <= A.address e) (extra a p).

Theorem coverage i model execute log a m es :
  delivered model execute i log a m es ->
  funded i a m = true -> covers i log a m es.
Proof.
  intros [_ [p [d [pkt [ev [agree _]]]]]]. unfold funded. rewrite ev, andb_true_iff.
  intros [reads room]. exists p. split; [exact agree|].
  destruct agree as [_ [_ [_ [_ [_ [_ [mapped _]]]]]]].
  split; [rewrite <- mapped; apply partition|].
  split; [now apply complete|].
  rewrite forallb_forall in room.
  assert (safe : forall e, In e (extra a p) -> C.stack + 256 <= A.address e < C.top).
  { intros e member. specialize (room _ member). rewrite andb_true_iff, N.leb_le, N.ltb_lt in room.
    unfold C.top in *. lia. }
  split; rewrite Forall_forall; intros e member; specialize (safe _ member); [|lia].
  split.
  - apply A.interval. unfold C.top in *. lia.
  - apply filter_In in member as [_ away]. now apply negb_true_iff in away.
Qed.
End PacketScratch.
