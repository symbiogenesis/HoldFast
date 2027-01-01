(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
Require Import packet_steps packet_interruption packet_storage_reader packet_storage_dispatch
  packet_storage_sharing packet_consumer packet_dispatch packet_readers.
Import ListNotations.

(* A context slot stores the 32 physical register words with their tags
   and initialization bits, the PC, return links and halt bit. Memory
   is shared. There is no copy of a previous byte or tag map to restore. *)
Module PacketStorageSwitch.
Import PacketSteps PacketStorageReader PacketStorageDispatch.

Record Slot := slot {
  address : N;
  words : list S.Word;
  returns_to : list N;
  halted : bool
}.

Definition save p :=
  slot (S.address p) (map (fun i => S.registers p (N.of_nat i)) (seq 0 32)) (S.links p) (S.halted p).

Definition restore m c :=
  S.state (address c) (fun r => if (r <? 32)%N then nth (N.to_nat r) (words c) None else None)
    (S.bytes m) (S.marks m) (returns_to c) (halted c).

Lemma exact_words m p :
  length (words (save p)) = 32 /\
  forall r, (r < 32)%N -> S.registers (restore m (save p)) r = S.registers p r.
Proof.
  split; [reflexivity|]. intros r small.
  cbn [restore save S.registers words]. rewrite (proj2 (N.ltb_lt _ _) small).
  assert (index : nth_error (seq 0 32) (N.to_nat r) = Some (N.to_nat r)).
  { rewrite nth_error_seq, (proj2 (Nat.ltb_lt (N.to_nat r) 32) ltac:(lia)). reflexivity. }
  apply nth_error_nth. rewrite nth_error_map, index. cbn [option_map]. now rewrite N2Nat.id.
Qed.

(* Nothing can accumulate authority outside those slots. Prove this
   from the instruction decoder before discarding out-of-bank values. *)
Definition physical s := forall r, (32 <= r)%N -> bank s r = C.Unknown.
Definition limited (result : Result) := forall es t, result = Some (es,t) -> physical t.

Lemma refused : limited None.
Proof. intros es t. discriminate. Qed.

Section Processor.
Context (s : Machine) (bounded : physical s).
Local Open Scope N_scope.

Lemma jump_ok pc events : limited (Some (events,jump s pc)).
Proof. intros es t eq. injection eq as <- <-. exact bounded. Qed.

Lemma written next links r value : r < 32 -> limited (write s next links r value).
Proof.
  intro small. unfold write. destruct (valid _); [|apply refused].
  destruct (r =? 0); [apply jump_ok|].
  intros es t eq k large. injection eq as <- <-. cbn [bank]. unfold replace.
  rewrite (proj2 (N.eqb_neq k r) ltac:(lia)). now apply bounded.
Qed.

Lemma read_ok r q width bits v : r < 32 -> limited (loaded s r q width bits v).
Proof.
  intro small. pose proof (written (pc s + 4) (returns s) _ v small) as result.
  unfold loaded. destruct (write _ _ _ _ _) as [[es t]|]; [|apply refused].
  intros changes u eq. injection eq as <- <-. exact (result _ _ eq_refl).
Qed.

Lemma store_ok q width v : limited (store_value s q width v).
Proof. intros es t eq. injection eq as <- <-. exact bounded. Qed.

Lemma transfer_ok w r x y : r < 32 -> limited (transfer s w r x y).
Proof.
  intro small. unfold transfer. destruct y; try apply refused. cbv zeta.
  destruct (_ && _); [|apply refused]. destruct (F.bits w 0 7 =? 0x23).
  - destruct (_ && _); [apply store_ok|apply refused].
  - destruct (_ && _); [|apply refused]. unfold read.
    destruct (B.little_endian _ _ _); [|apply refused].
    destruct (F.bits w 0 7 =? 0x0f); [destruct (_ && _)|]; first [apply refused|now apply read_ok].
Qed.

Lemma branch_ok w x y : limited (branch s w x y).
Proof.
  unfold branch. destruct x,y; try apply refused.
  match goal with |- limited (match ?b with Some _ => _ | _ => _ end) => destruct b end;
    [apply jump_ok|apply refused].
Qed.

Theorem instruction w : limited (execute s w).
Proof.
  pose proof (PacketInterruption.register_number w 7) as small.
  unfold execute. cbv zeta.
  destruct (existsb _ _); [now apply transfer_ok|].
  destruct (F.bits w 0 7 =? 0x63); [apply branch_ok|].
  destruct (F.bits w 0 7 =? 0x6f).
  - destruct (F.bits w 7 5 =? 1); [apply written; reflexivity|].
    destruct (F.bits w 7 5 =? 0); [apply jump_ok|apply refused].
  - destruct (w =? 0x700e7).
    + destruct (bank s _); first [apply refused|apply written; reflexivity].
    + destruct (w =? 0x8067).
      * destruct (bank s _); try apply refused. destruct (returns s); [apply refused|].
        destruct (_ =? _); [|apply refused]. intros es t eq. injection eq as <- <-. exact bounded.
      * destruct (F.bits w 0 7 =? 0x37); [now apply written|].
        destruct (F.bits w 0 7 =? 0x17); [now apply written|].
        destruct (w =? 0x03c4805b); [|now apply written].
        destruct (bank s _); try apply refused. destruct (_ =? _); [apply jump_ok|apply refused].
Qed.
End Processor.

Lemma execution text s rows t : Steps text s rows t -> physical s -> physical t.
Proof.
  induction 1 as [s|s w es t rows u _ _ next _ ih]; [auto|].
  intro ok. apply ih. exact (instruction _ ok _ _ _ next).
Qed.

Lemma starting s i : physical (L.isolated s i).
Proof.
  intros r large. cbn [L.isolated bank].
  repeat match goal with |- context [N.eqb r ?n] => rewrite (proj2 (N.eqb_neq r n) ltac:(lia)) end.
  reflexivity.
Qed.

Theorem reachable s xs ys :
  T.Reach s xs ys -> Forall (fun pair => physical (snd pair)) xs.
Proof.
  induction 1 as [i|xs ys k i path ih|pre k t post ys code rows u path ih steps|
      pre k t post ys rows u path ih wipe].
  - constructor; [apply starting|constructor].
  - constructor; [apply starting|exact ih].
  - rewrite Forall_app in ih |- *. destruct ih as [first rest]. inversion rest; subst.
    split; [exact first|]. constructor; [eapply execution; eassumption|assumption].
  - rewrite Forall_app in ih |- *. destruct ih as [first rest]. inversion rest; subst. now split.
Qed.

Lemma reload out lo hi p s m :
  tracked out lo hi p s -> preserved out m -> physical s ->
  tracked out lo hi (restore m (save p)) s.
Proof.
  intros [same [[bytes marks] limited]] kept bounds. split; [|now split].
  destruct same as [position registers data tags stack stop]. destruct kept as [mem flags].
  constructor; try assumption.
  - intro r. destruct (N.lt_ge_cases r 32) as [inside|outside].
    + change (S.operand (S.registers (restore m (save p)) r) = bank s r).
      rewrite (proj2 (exact_words m p) r inside). exact (registers r).
    + rewrite (bounds _ outside). cbn [S.expand bank restore S.registers].
      now rewrite (proj2 (N.ltb_ge _ _) outside).
  - cbn [restore S.bytes]. congruence.
  - intro g. specialize (tags g).
    cbn [S.expand restore PacketSteps.tags S.bytes S.marks] in tags |- *.
    now rewrite mem, flags, <- bytes, <- marks.
Qed.

Definition switch b :=
  table (next b)
    (map (fun pair => (fst pair,restore (latch b) (save (snd pair)))) (active b)) (latch b).

Lemma restored out lo hi cfg s b t old :
  D.Valid cfg s t old -> Matches out lo hi b t -> Matches out lo hi (switch b) t.
Proof.
  intros valid [n rel rep kept locked].
  pose proof (reachable _ _ _ (D.reached _ _ _ _ valid)) as bounded.
  constructor; cbn [switch active latch next]; try assumption.
  - clear - rel kept bounded. induction rel as [|[k p] [j v] xs ys [id safe] tail ih]; [constructor|].
    inversion bounded; subst. constructor; [split; [exact id|]|apply ih; assumption].
    apply reload; assumption.
  - now destruct (active b).
Qed.

(* Each list boundary is an interrupt between dispatcher requests.
   Empty batches allow repeated save/restore with no intervening work. *)
Fixpoint batches cfg b (schedule : list (list Input)) : list (option D.Reply) * Table :=
  match schedule with
  | [] => ([],b)
  | inputs :: rest =>
    let '(rows,c) := dispatch cfg (switch b) inputs in
    let '(later,final) := batches cfg c rest in (rows ++ later,final)
  end.

Lemma sequence cfg b inputs rest :
  dispatch cfg b (inputs ++ rest) =
    let '(rows,c) := dispatch cfg b inputs in
    let '(later,final) := dispatch cfg c rest in (rows ++ later,final).
Proof.
  revert b. induction inputs as [|[[quanta h] r] inputs ih]; intro b.
  - cbn [app dispatch]. now destruct (dispatch _ _ _).
  - cbn [app dispatch]. destruct (step _ _ _ _ _) as [[a c]|]; rewrite ih;
      destruct (dispatch _ _ inputs) as [rows u], (dispatch _ u rest); reflexivity.
Qed.

Theorem interrupted cfg out lo hi s b c t old schedule :
  D.Valid cfg s t old -> Matches out lo hi b t -> Matches out lo hi c t ->
  let '(observed,after) := batches cfg b schedule in
  let '(expected,last) := dispatch cfg c (concat schedule) in
  observed = expected /\
  exists u dead, D.Valid cfg s u dead /\ Matches out lo hi after u /\ Matches out lo hi last u.
Proof.
  revert b c t old. induction schedule as [|inputs rest ih]; intros b c t old valid packed original.
  - split; [reflexivity|]. exists t,old. auto.
  - pose proof (histories _ _ _ cfg _ _ inputs (restored _ _ _ _ _ _ _ _ valid packed)) as suspended.
    pose proof (histories _ _ _ cfg _ _ inputs original) as reference.
    cbn [batches concat]. rewrite sequence.
    destruct (dispatch cfg (switch b) inputs) as [first x], (dispatch cfg c inputs) as [second y].
    destruct suspended as [-> saved]. destruct reference as [-> model].
    destruct (D.histories _ _ _ _ (requests inputs) valid) as [past [ok _]].
    specialize (ih _ _ _ _ ok saved model).
    destruct (batches _ _ _), (dispatch _ _ _). destruct ih as [-> final]. now split.
Qed.

(* [Draining the readers](packet_storage_sharing.v#completion) reuses the resulting relation. *)
Theorem resume cfg out lo hi s b t old schedule code raw a d :
  (forall i, L.confined lo hi (L.isolated s i)) ->
  D.Valid cfg s t old -> Matches out lo hi b t ->
  Y.blocked code raw out -> PacketStorageSharing.reuse code raw a d out ->
  let '(observed,after) := batches cfg b schedule in
  observed = fst (dispatch cfg b (concat schedule)) /\
  PacketStorageSharing.policy cfg out lo hi code raw a d s after.
Proof.
  intros start valid paired blocked reuse.
  pose proof (interrupted _ _ _ _ _ _ _ _ _ schedule valid paired paired) as same.
  destruct (batches _ _ _), (dispatch _ _ _).
  destruct same as (equal & u & dead & final & live & _).
  split; [exact equal|]. exact (PacketStorageSharing.recover _ _ _ _ _ _ _ _ _ _ _ _ start final live blocked reuse).
Qed.

Theorem on_return reader code raw reply a d inp :
  Y.use reader code raw reply a d inp ->
  exists rows out, K.segment reader (caller raw reply) rows out /\ preserved reply out /\
    S.registers out 14 = grant a d inp /\
    if O.live inp then
      let '(lo,hi) := L.extent a d inp in
      forall cfg i b schedule, begin cfg out i = Some b ->
        let '(observed,after) := batches cfg b schedule in
        observed = fst (dispatch cfg b (concat schedule)) /\
        exists s, V.reads s a d inp /\ S.Represents out s /\
          PacketStorageSharing.policy cfg out lo hi code raw a d s after
    else Y.available code raw out a d /\ forall cfg i, begin cfg out i = None.
Proof.
  intros (rows & out & path & same & word & flag & _ & _ & single & [s [rep view]] & reuse).
  exists rows,out. split; [exact path|]. split; [exact same|]. split; [exact word|].
  unfold Y.lifecycle in single. destruct (O.live inp).
  2: { split; [exact single|intros cfg i; unfold begin; now rewrite flag]. }
  pose proof (L.starts _ _ _ _ view) as start. destruct (L.extent _ _ _) as [lo hi].
  intros cfg i b schedule opened.
  destruct (initial _ _ _ _ _ _ _ rep start opened) as [t [init paired]].
  pose proof (resume _ _ _ _ _ _ _ _ schedule _ _ _ _ start (D.initial _ _ _ _ init)
    paired (proj1 single) reuse) as certified.
  destruct (batches _ _ _) as [observed after].
  split; [exact (proj1 certified)|]. exists s. split; [exact view|]. split; [exact rep|exact (proj2 certified)].
Qed.

End PacketStorageSwitch.
