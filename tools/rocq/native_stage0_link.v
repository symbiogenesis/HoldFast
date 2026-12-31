(* SPDX-License-Identifier: Apache-2.0 *)
(* Relocate the [call blocks](native_stage0_activation.v#dispatch) in a
   single decoder image. The child supplies its own instruction execution. *)
From Stdlib Require Import Lists.List Strings.String NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import packet_steps.
Import ListNotations PacketBlock.
Local Open Scope N_scope.

Module StageLink.
Module P := PacketSteps.
Module C := P.C.
Module F := P.F.


Definition located text addr code :=
  exists pre post, text = pre ++ code ++ post /\ addr = F.base + F.extent pre.

Lemma extend text s log t extra :
  P.Steps text s log t -> P.Steps (text ++ extra) s log t.
Proof.
  induction 1; [constructor|]. econstructor; [assumption| |eassumption|assumption].
  unfold P.fetch in *. destruct (_ && _); [|discriminate].
  now rewrite nth_error_app1 by (apply nth_error_Some; congruence).
Qed.

Theorem relocate text code s t :
  located text (P.pc s) code -> Block code s t ->
  exists log, P.Steps text s log t /\ map P.word log = code /\ P.pc t = P.pc s + F.extent code.
Proof.
  intros [pre [post [-> at_pc]]] steps.
  destruct (from_words _ _ _ steps pre at_pc) as [log [ran all]].
  exists log. split; [rewrite app_assoc; now apply extend|assumption].
Qed.

(* Aligned store displacements also exclude 1, 2 and 6 in the low field. *)
Definition reserved r := (r =? 1) || (r =? 2) || (r =? 6).
Definition ordinary w :=
  negb (F.bits w 0 7 =? 0x6f) && negb (w =? 0x700e7) && negb (w =? 0x8067) &&
  negb (reserved (F.bits w 7 5)) && negb (F.bits w 0 7 =? 0x63) && negb (w =? 0x03c4805b).
Definition intact s t := P.returns t = P.returns s /\
  forall r, r = 0 \/ reserved r = true -> P.bank t r = P.bank s r.
Definition safe s (x : P.Result) := forall es t, x = Some (es,t) -> intact s t.

Lemma write s next rd v :
  reserved rd = false -> safe s (P.write s next (P.returns s) rd v).
Proof.
  intros away es t. unfold P.write. destruct (P.valid _); [|discriminate].
  destruct (rd =? 0) eqn:zero; injection 1 as <- <-; split; try reflexivity.
  intros r keep. cbn [P.bank]. unfold P.replace.
  destruct (N.eqb_spec r rd) as [->|]; [|reflexivity]. apply N.eqb_neq in zero.
  destruct keep; congruence.
Qed.

Lemma read s rd addr width tagged :
  reserved rd = false -> safe s (P.read s rd addr width tagged).
Proof.
  intro away. unfold P.read. destruct (P.B.little_endian _ _ _) as [bits|]; [|intros ? ?; discriminate].
  destruct tagged; [destruct (_ && _); [|intros ? ?; discriminate]|];
    unfold P.loaded; intros es t;
    match goal with |- context [P.write s ?q _ rd ?v] =>
      destruct (P.write s q (P.returns s) rd v) as [[effects u]|] eqn:E; [|discriminate];
      injection 1 as <- <-; exact (write _ _ _ _ away _ _ E)
    end.
Qed.

Lemma store s addr width v : safe s (P.store_value s addr width v).
Proof. intros es t. unfold P.store_value. injection 1 as <- <-. split; reflexivity. Qed.

Lemma transfer s w x y :
  (F.bits w 0 7 =? 0x23) || negb (reserved (F.bits w 7 5)) = true ->
  safe s (P.transfer s w (F.bits w 7 5) y x).
Proof.
  unfold P.transfer. destruct x; try (intros _ ? ?; discriminate).
  destruct (_ && _); [|intros _ ? ?; discriminate].
  destruct (F.bits w 0 7 =? 0x23).
  - intros _. destruct (_ && _); [apply store|intros ? ?; discriminate].
  - intro H. apply orb_true_iff in H as [H|H]; [discriminate|].
    apply negb_true_iff in H.
    destruct (_ && _); [now apply read|intros ? ?; discriminate].
Qed.

Lemma step s w : ordinary w = true -> safe s (P.execute s w).
Proof.
  unfold ordinary. rewrite !andb_true_iff. intros [[[[[no_call a] b] ok] c] d].
  apply negb_true_iff in no_call,a,b,c,d.
  unfold P.execute. rewrite no_call,a,b,c,d.
  destruct (existsb _ _); [apply transfer; now rewrite ok,orb_true_r|].
  apply negb_true_iff in ok.
  destruct (F.bits w 0 7 =? 0x37); [now apply write|].
  destruct (F.bits w 0 7 =? 0x17); [now apply write|].
  now apply write.
Qed.

Theorem preserve code s t :
  Block code s t -> forallb ordinary code = true -> intact s t.
Proof.
  induction 1 as [s|s w es u code t ready retired advanced steps ih].
  - split; reflexivity.
  - cbn [forallb]. rewrite andb_true_iff. intros [first rest].
    destruct (step _ _ first _ _ retired) as [stack cra].
    destruct (ih rest) as [stack' cra']. split; [congruence|].
    intros r protected. rewrite (cra' r protected). now apply cra.
Qed.

Definition ret := 0x8067.
Definition direct addr dest w :=
  (w <? 2^32) && negb (existsb (N.eqb (N.land w 0x707f))
    [0x200f;0x4003;0x2003;0x3003;0x4023;0x23;0x2023;0x3023]) &&
  (F.bits w 0 7 =? 0x6f) && (F.bits w 7 5 =? 1) &&
  (F.jump_pc addr w =? dest) && F.aligned dest && (F.base <=? dest) && (dest <? 2^36) &&
  (addr + 4 <? 2^36).

Definition enter s dest :=
  P.machine dest (P.replace (P.bank s) 1 (C.Link (P.pc s+4))) (P.memory s) (P.tags s)
    ((P.pc s+4) :: P.returns s) false.

Definition back (u : P.Machine) next stack :=
  P.machine next (P.bank u) (P.memory u) (P.tags u) stack false.

Theorem invoke text s dest w :
  P.stopped s = false -> P.fetch text (P.pc s) = Some w ->
  direct (P.pc s) dest w = true ->
  exists e, P.Steps text s [P.retired (P.pc s) w e] (enter s dest).
Proof.
  intros live fetch valid. unfold direct in valid. rewrite !andb_true_iff in valid.
  destruct valid as [[[[[[[[_ form] op] rd] offset] _] _] _] ok].
  apply N.eqb_eq in op,rd,offset.
  apply negb_true_iff in form.
  exists [P.Register 1 1 (P.packed (C.Link (P.pc s + 4)))].
  econstructor; [exact live|assumption| |constructor].
  unfold P.execute. rewrite form,op,rd,offset.
  change (P.write s dest ((P.pc s+4)::P.returns s) 1 (C.Link (P.pc s+4)) =
     Some ([P.Register 1 1 (P.packed (C.Link (P.pc s + 4)))],enter s dest)).
  unfold P.write. cbn [P.valid P.cursor]. now rewrite ok.
Qed.

Theorem resume text u next stack :
  P.stopped u = false -> P.fetch text (P.pc u) = Some ret ->
  P.bank u 1 = C.Link next -> P.returns u = next :: stack ->
  P.Steps text u [P.retired (P.pc u) ret []] (back u next stack).
Proof.
  intros live fetch link stack_ok. econstructor; [assumption|assumption| |constructor].
  change (match P.bank u 1, P.returns u with
          | C.Link target, h :: tail =>
            if target =? h then Some (([] : list P.Effect), back u target tail) else None
          | _,_ => None
          end = Some ([],back u next stack)).
  now rewrite link,stack_ok,N.eqb_refl.
Qed.

End StageLink.
