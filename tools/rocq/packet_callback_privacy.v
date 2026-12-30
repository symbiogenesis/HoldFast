(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool NArith.NArith Lia.
Require Import packet_steps packet_callback packet_registers packet_context_roots.
Import ListNotations.

(* A callback sees its own bank and external memory. Changing the saved
   validator's entire stack, including tags and initialized locations,
   preserves admission, all retired instructions and the next refusal. *)
Module PacketCallbackPrivacy.
Import PacketSteps PacketCallback.
Local Open Scope N_scope.

Definition external s t :=
  forall q, outside q ->
    B.last_write (memory t) q = B.last_write (memory s) q /\ tags t (q/8) = tags s (q/8).

Record same s t : Prop := {
  position : pc t = pc s;
  regs : bank t = bank s;
  stack : returns t = returns s;
  status : stopped t = stopped s;
  frame : external s t
}.

Lemma symmetric s t : same s t -> same t s.
Proof.
  intros [p r k st bytes]. constructor; try congruence.
  intros q far. destruct (bytes q far) as [x y]. now rewrite x, y.
Qed.

Lemma exposure s t waiting :
  same s t -> R.same_public S.stack (inventory s waiting) (inventory t waiting).
Proof.
  intro eq. split.
  - cbn [inventory R.running]. now rewrite (regs _ _ eq).
  - split; [reflexivity|]. intros q cap away. rewrite !census.
    assert (far : outside q).
    { assert (~ (C.stack <= q < C.top)).
      { intro inside. apply Bool.diff_false_true. rewrite <- away. now apply E.A.interval. }
      unfold outside. lia. }
    destruct (frame _ _ eq q far) as [bytes tag]. now rewrite bytes, tag.
Qed.

Lemma accepted s t waiting :
  same s t -> check s waiting = true -> check t waiting = true.
Proof.
  intro eq. unfold check. rewrite !andb_true_iff, (regs _ _ eq).
  intros [approved cursor]. split; [|assumption].
  exact (proj1 (R.private_tags _ _ _ approved (exposure s t waiting eq))).
Qed.

Theorem admission s t waiting :
  same s t -> check s waiting = check t waiting.
Proof.
  intro eq. pose proof (accepted s t waiting eq) as forward.
  pose proof (accepted t s waiting (symmetric _ _ eq)) as back.
  destruct (check s waiting), (check t waiting); intuition.
Qed.

Definition matches (x y : Result) :=
  match x,y with
  | Some (es,u), Some (fs,v) => es = fs /\ same u v
  | None, None => True
  | _, _ => False
  end.

Lemma same_byte q n x y addr bits : B.last_write y q = B.last_write x q ->
  B.last_write (C.store_bytes n addr bits y) q = B.last_write (C.store_bytes n addr bits x) q.
Proof.
  revert x y addr bits. induction n as [|n ih]; intros x y addr bits equal; [exact equal|].
  cbn [C.store_bytes]. apply ih. cbn [B.last_write]. now rewrite equal.
Qed.

Section Instruction.
Context (s t : Machine) (agreement : same s t).

Ltac unchanged :=
  destruct agreement as [location banks links active public];
  split; [reflexivity|constructor; cbn [pc bank memory tags returns stopped jump];
          first [exact public|congruence]].

Lemma goto next es : matches (Some (es,jump s next)) (Some (es,jump t next)).
Proof. unchanged. Qed.

Lemma written next stack rd v :
  matches (write s next stack rd v) (write t next stack rd v).
Proof.
  unfold write. destruct (valid v); [|exact I]. destruct (rd =? 0); [apply goto|unchanged].
Qed.

Lemma loaded_same rd addr width bits v :
  matches (loaded s rd addr width bits v) (loaded t rd addr width bits v).
Proof.
  unfold loaded. rewrite (position _ _ agreement), (stack _ _ agreement).
  pose proof (written (pc s + 4) (returns s) rd v) as compare.
  destruct (write s _ _ _ _) as [[es u]|], (write t _ _ _ _) as [[fs z]|];
    cbn [matches] in *; intuition congruence.
Qed.

Lemma reading rd addr width tagged :
  0 < width -> (forall a, addr <= a < addr+width -> outside a) ->
  matches (read s rd addr width tagged) (read t rd addr width tagged).
Proof.
  intros nonempty range. unfold read.
  assert (read_eq : B.little_endian (memory t) addr (N.to_nat width) =
                    B.little_endian (memory s) addr (N.to_nat width)).
  { apply V.read_frame. intros q inside. apply (frame _ _ agreement q), range. lia. }
  rewrite read_eq.
  destruct (B.little_endian (memory s) addr (N.to_nat width)) as [bits|]; [|exact I].
  destruct tagged; [|apply loaded_same].
  rewrite (proj2 (frame _ _ agreement addr (range addr ltac:(lia)))).
  destruct (_ && _); [apply loaded_same|exact I].
Qed.

Lemma storing addr width v :
  matches (store_value s addr width v) (store_value t addr width v).
Proof.
  destruct agreement as [location banks links active public].
  split; [reflexivity|]. constructor; cbn [pc bank returns stopped]; try congruence.
  intros q far. destruct (public q far) as [byte cap]. cbn [memory tags]. unfold replace.
  split; [now apply same_byte|now rewrite cap].
Qed.

Context (world : A.Bank) (disjoint : apart world) (safe : confined world s).

Lemma transfer_equal w rd y x : bounded world x ->
  matches (transfer_in (fun _ _ => true) s w rd y x) (transfer_in (fun _ _ => true) t w rd y x).
Proof.
  destruct x as [| |lo pos hi perm| | |]; intro allowed; try exact I.
  unfold transfer_in. cbv zeta. destruct (_ && _) eqn:access; [|exact I].
  destruct (F.bits w 0 7 =? 0x23).
  - clear access. destruct (_ && _); [apply storing|exact I].
  - rewrite !andb_true_iff, !N.leb_le in access. apply reading.
    + repeat match goal with |- 0 < (if ?b then _ else _) => destruct b end; reflexivity.
    + intros a inside. apply disjoint, allowed. lia.
Qed.

Lemma branch_equal w x y : matches (branch s w x y) (branch t w x y).
Proof.
  unfold branch. destruct x, y; try exact I.
  match goal with |- matches (match ?b with Some _ => _ | _ => _ end) _ => destruct b end;
    [rewrite (position _ _ agreement); apply goto|exact I].
Qed.

Theorem instruction w : matches (step s w) (step t w).
Proof.
  unfold step, execute_with. cbv zeta.
  rewrite (regs _ _ agreement), (position _ _ agreement), (stack _ _ agreement).
  destruct (existsb _ _); [apply transfer_equal; exact (proj1 (roots _ _ safe _ (index _ _)))|].
  destruct (F.bits w 0 7 =? 0x63); [apply branch_equal|].
  destruct (F.bits w 0 7 =? 0x6f).
  - destruct (F.bits w 7 5 =? 1); [apply written|].
    destruct (F.bits w 7 5 =? 0); [apply goto|exact I].
  - destruct (w =? 0x700e7).
    + destruct (bank s _); first [exact I|apply written].
    + destruct (w =? 0x8067).
      * destruct (bank s _); try exact I. destruct (returns s); [exact I|].
        destruct (_ =? _); [unchanged|exact I].
      * destruct (F.bits w 0 7 =? 0x37); [apply written|].
        destruct (F.bits w 0 7 =? 0x17); [apply written|].
        destruct (w =? 0x03c4805b); [|apply written].
        destruct (bank s _); try exact I. destruct (_ =? _); [apply goto|exact I].
Qed.
End Instruction.

Theorem replay text s rows u world :
  Trace text s rows u -> apart world -> confined world s ->
  forall t, same s t -> exists v, Trace text t rows v /\ same u v /\
    forall w, matches (step u w) (step v w).
Proof.
  induction 1 as [s|s w changes mid tail u active fetch executed rest ih]; intros apart_s safe t eq.
  - exists t. split; [constructor|]. split; [assumption|exact (instruction s t eq world apart_s safe)].
  - pose proof (instruction s t eq world apart_s safe w) as pair.
    rewrite executed in pair. destruct (step t w) as [[other next]|] eqn:done; [|contradiction].
    destruct pair as [<- same_mid].
    destruct (ih apart_s (proj1 (PacketCallback.instruction world s safe apart_s w _ _ executed))
      next same_mid) as [v [path later]].
    exists v. split; [|exact later]. rewrite <- (position _ _ eq).
    econstructor; [now rewrite (status _ _ eq)|now rewrite (position _ _ eq)|exact done|exact path].
Qed.

Definition startup s registers :=
  machine F.base registers (memory s) (tags s) [] false.

Lemma start s t registers : external s t -> same (startup s registers) (startup t registers).
Proof. intro equal. constructor; try reflexivity. exact equal. Qed.

Definition private_run s t :=
  forall regs waiting,
    let a := startup s regs in let b := startup t regs in
    check a waiting = check b waiting /\
    (admitted a waiting -> forall text rows,
      ((exists u, Trace text a rows u) <-> (exists v, Trace text b rows v)) /\
      forall u, Trace text a rows u -> exists v, Trace text b rows v /\ same u v /\
        forall w, matches (step u w) (step v w)).

Theorem indistinguishable s t : external s t -> private_run s t.
Proof.
  intros unchanged regs waiting a b. pose proof (start _ _ regs unchanged) as eq.
  pose proof (admission a b waiting eq) as checks. split; [exact checks|].
  intros [fixed approved] text rows.
  assert (forward : forall u, Trace text a rows u -> exists v, Trace text b rows v /\
      same u v /\ forall w, matches (step u w) (step v w)).
  { intros u path. exact (replay _ _ _ _ _ path
      (separate _ (proj1 (proj1 (andb_true_iff _ _) approved)))
      (initial _ _ fixed approved) _ eq). }
  split; [|exact forward]. split.
  - intros [u path]. destruct (forward _ path) as [v [steps _]]. now exists v.
  - intros [v path]. rewrite checks in approved.
    destruct (replay _ _ _ _ _ path (separate _ (proj1 (proj1 (andb_true_iff _ _) approved)))
      (initial b waiting fixed approved) a (symmetric _ _ eq)) as [u [steps _]]. now exists u.
Qed.

Theorem save_private s t : V.preserves s t -> private_run s t.
Proof.
  intro framed. apply indistinguishable. intros q far. apply framed. unfold outside, C.top in far. lia.
Qed.

End PacketCallbackPrivacy.
