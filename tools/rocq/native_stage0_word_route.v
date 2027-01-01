(* SPDX-License-Identifier: Apache-2.0 *)
(* Recover the retired PCs of the [writer body](native_stage0_word_image.v#execute)
   from the emitted words, including the return stack for nested calls. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import packet_steps native_stage0_link native_stage0_word_image native_stage0_ir
  native_stage0_activation native_stage0_branches native_stage0_envelope native_stage0_word
  native_stage0_machine native_stage0_bank native_stage0_path native_stage0_layout native_stage0_cursors
  native_stage0_arguments native_stage0_window.
Import ListNotations.
Local Open Scope N_scope.

Module StageWordRoute.
Import StageLink StageWordImage.

Definition straight s (r : P.Result) :=
  forall es t, r = Some (es,t) -> P.pc t = P.pc s + 4 /\ P.returns t = P.returns s.

Lemma write s rd v : straight s (P.write s (P.pc s+4) (P.returns s) rd v).
Proof.
  intros es t. unfold P.write. destruct (P.valid v); [|discriminate].
  destruct (rd =? 0); injection 1 as <- <-; now split.
Qed.

Lemma read s rd a size tag : straight s (P.read s rd a size tag).
Proof.
  unfold P.read. destruct (P.B.little_endian _ _ _) as [x|]; [|intros ? ?; discriminate].
  destruct tag; [destruct (_ && _); [|intros ? ?; discriminate]|];
    unfold P.loaded; intros es t;
    match goal with |- context [P.write _ _ _ _ ?v] =>
      destruct (P.write _ _ _ _ v) as [[e u]|] eqn:E; [|discriminate];
      injection 1 as <- <-; exact (write _ _ _ _ _ E)
    end.
Qed.

Lemma store s a size v : straight s (P.store_value s a size v).
Proof. intros es t. unfold P.store_value. injection 1 as <- <-. now split. Qed.

Lemma transfer s w rd x y : straight s (P.transfer s w rd x y).
Proof.
  unfold P.transfer. destruct y; try (intros ? ?; discriminate).
  destruct (_ && _); [|intros ? ?; discriminate].
  destruct (F.bits w 0 7 =? 0x23); destruct (_ && _); try (intros ? ?; discriminate).
  - apply store.
  - apply read.
Qed.

Definition fixed w :=
  negb (F.bits w 0 7 =? 0x63) && negb (w =? 0x700e7) && negb (w =? 0x03c4805b).

Lemma call s next returns v es t :
  P.write s next returns 1 v = Some (es,t) -> (P.pc t,P.returns t) = (next,returns).
Proof.
  unfold P.write. destruct (P.valid v); [|discriminate]. now injection 1 as <- <-.
Qed.

Definition successor p stack w :=
  if existsb (N.eqb (N.land w 0x707f)) [0x200f;0x4003;0x2003;0x3003;0x4023;0x23;0x2023;0x3023]
  then (p+4,stack)
  else if F.bits w 0 7 =? 0x6f then
    (F.jump_pc p w, if F.bits w 7 5 =? 1 then (p+4)::stack else stack)
  else if w =? ret then (hd 0 stack,tl stack)
  else (p+4,stack).

Theorem step s w es t :
  fixed w = true -> P.execute s w = Some (es,t) ->
  (P.pc t,P.returns t) = successor (P.pc s) (P.returns s) w.
Proof.
  unfold fixed. rewrite !andb_true_iff,!negb_true_iff.
  intros [[no_branch no_indirect] no_special].
  unfold P.execute,successor,ret. rewrite no_branch,no_indirect,no_special.
  destruct (existsb _ _).
  - intro executed. destruct (transfer _ _ _ _ _ _ _ executed). now f_equal.
  - destruct (F.bits w 0 7 =? 0x6f).
    + destruct (F.bits w 7 5 =? 1).
      * intro executed. exact (call _ _ _ _ _ _ executed).
      * destruct (F.bits w 7 5 =? 0); [|discriminate].
        generalize (F.jump_pc (P.pc s) w). intros next. now injection 1 as <- <-.
    + destruct (w =? 0x8067).
      * destruct (P.bank s _) as [| | | | |target]; try discriminate.
        destruct (P.returns s) as [|pc rest]; [discriminate|].
        destruct (N.eqb_spec target pc); [|discriminate]. subst. now injection 1 as <- <-.
      * destruct (F.bits w 0 7 =? 0x37); [|destruct (F.bits w 0 7 =? 0x17)];
          intro executed; destruct (write _ _ _ _ _ executed); now f_equal.
Qed.

Fixpoint pcs p stack code :=
  match code with
  | [] => []
  | w :: more =>
    let next := successor p stack w in
    p :: pcs (fst next) (snd next) more
  end.

Theorem follows text s log t :
  P.Steps text s log t -> forallb fixed (map P.word log) = true ->
  map P.location log = pcs (P.pc s) (P.returns s) (map P.word log).
Proof.
  induction 1 as [|s w es u rows v live fetch executed rest ih]; [reflexivity|].
  cbn [map P.word P.location forallb pcs]. rewrite andb_true_iff. intros [word more].
  rewrite <- (step _ _ _ _ word executed), (ih more). reflexivity.
Qed.

Definition body := pcs approved [] route.

Theorem complete s log t :
  P.Steps text s log t -> map P.word log = route -> P.pc s = approved ->
  map P.location log = body.
Proof.
  intros steps words pc. rewrite (follows _ _ _ _ steps), words, pc.
  - generalize (P.returns s). intro stack. unfold body. vm_compute. reflexivity.
  - rewrite words. vm_compute. reflexivity.
Qed.

Definition charged env :=
  StageEnvelope.price false 256 env 31 StageWord.caller = 368 /\
  StageActivation.limit false 256 env 31 StageWord.caller = 324 /\
  StageBranches.limit 256 env StageWord.caller = 4 /\
  StageMachine.peak false 256 env 31 StageWord.caller = Some 448%nat /\
  StageEnvelope.limit 256 env StageWord.caller = 1.

Definition reservation env :=
  option_map (fun size => N.of_nat (StageBank.overflow 31 + size) +
    16 * StageEnvelope.limit 256 env StageWord.caller)
    (StageMachine.peak false 256 env 31 StageWord.caller).

Definition saves cold := cold + N.of_nat (StageBank.overflow 31 +
  StageLayout.bytes [NativeStage0IR.SlotCap;NativeStage0IR.SlotCap;NativeStage0IR.SlotCap;
                     NativeStage0IR.SlotCap;NativeStage0IR.SlotInt;NativeStage0IR.SlotInt]).

(* The child needs no overflow. Its own two cells start above the control
   saves, and the next invocation reuses all three reservations. *)
Theorem placement env cold bytes :
  charged env -> reservation env = Some bytes ->
  C.stack <= cold -> cold mod 16 = 0 -> cold + bytes <= C.top ->
  let pos := saves cold in
  StageArguments.region 31 cold pos /\ StageCursors.room 31 7 pos /\
  StageCursors.guard 31 7 pos = cold + 544 /\
  StageCursors.high 31 7 pos + N.of_nat (StageLayout.bytes
    [NativeStage0IR.SlotInt;NativeStage0IR.SlotInt]) = cold + bytes.
Proof.
  intros [_ [_ [_ [peak depth]]]].
  unfold reservation. rewrite peak,depth. intro size. change (Some 576 = Some bytes) in size.
  injection size as <-. intros low aligned fits. cbn zeta. set (pos := saves cold).
  assert (offset : pos = cold+160) by reflexivity.
  assert (pad : pos mod 16 = 0).
  { rewrite offset. replace 160 with (10*16) by reflexivity. now rewrite N.Div0.mod_add. }
  assert (control : StageCursors.guard 31 7 pos = cold + 544).
  { change (pos + 384 = cold + 544). lia. }
  split.
  - split.
    + apply StagePath.space with (endpos := cold+576); try assumption; [lia|].
      change (cold + 112 <= cold+576). lia.
    + change (cold+112 <= pos). lia.
  - assert (top : StageCursors.high 31 7 pos + 16 = cold + 576)
      by (unfold StageCursors.high; lia).
    split; [|exact (conj control top)].
    split; [|lia]. apply StagePath.space with (endpos := cold+576); try assumption; try lia.
    change (pos+384 <= cold+576). lia.
Qed.

End StageWordRoute.
