(* SPDX-License-Identifier: Apache-2.0 *)

(* Replay the same [private stack](native_stage0_path.v#placed) and register
   proofs for the original and optimized terms of both annotated exports. *)
From Stdlib Require Import Strings.String Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_trace native_stage0_guard native_stage0_work
  native_stage0_bank native_stage0_layout native_stage0_machine native_stage0_realization
  native_stage0_delivery native_stage0_activation native_stage0_erasure native_stage0_export
  native_stage0_authority native_stage0_stack native_stage0_pipeline native_stage0_path
  native_stage0_fault native_stage0_overflow native_stage0_unwind.
Import ListNotations NativeStage0IR StageTrace StageBank StageMachine StageLayout StagePipeline.
Local Open Scope nat_scope.

Module StageRoute.
Module A := StageActivation.
Module P := StagePath.
Module U := StageUnwind.

Record budget := Limits {
  width : nat;
  room : nat;
  statements : N;
  transfers : N
}.

Definition estimate compact env code :=
  let body := lower [] code in
  let target := link env in
  let n := count compact body in
  if StageStack.ready 256 env [] code && StageAuthority.framed body &&
     A.checks 256 target body && (n <=? 82) then
    match peak compact 256 target n body, StageWork.limit 256 target body with
    | Some extra, Some steps =>
        Some (Limits n (overflow n + extra) steps (A.limit compact 256 target n body))
    | _,_ => None
    end
  else None.

Definition within after before :=
  (width after <=? width before) && (room after <=? room before) &&
  (statements after <=? statements before)%N && (transfers after <=? transfers before)%N.

Definition compare env code :=
  match estimate false env code, estimate true env code,
        estimate false (dispatch env) (emit env code), estimate true (dispatch env) (emit env code) with
  | Some a, Some b, Some c, Some d =>
      if within b a && within c a && within d b && within d c then Some (a,b,c,d) else None
  | _,_,_,_ => None
  end.

Definition report env (rows : list (string * IRStmt)) :=
  map (fun '(name,code) => (name,compare env code)) rows.

(* A terminal surcharge is paid once. A trapped child still reloads and
   clears the caller save area. A policy denial omits every pending suffix.
   These are symbolic charges, independent of target cycle costs. *)
Local Open Scope N_scope.

Definition amount visit word trap denial (x : P.observation) :=
  visit * P.visits (snd x) + word * P.words (snd x) +
  match P.status (fst x) with P.Returned => 0 | P.Trapped => trap | P.Stopped => denial end.

Definition limit visit word trap denial b :=
  visit * statements b + word * transfers b + N.max trap denial.

Theorem allowance b x :
  P.visits (snd x) <= statements b -> P.words (snd x) <= transfers b ->
  forall visit word trap denial, amount visit word trap denial x <= limit visit word trap denial b.
Proof.
  intros visits words visit word trap denial.
  unfold amount,limit. apply N.add_le_mono.
  - apply N.add_le_mono; now apply N.mul_le_mono_l.
  - destruct (P.status _); lia.
Qed.

Definition settled b x source :=
  let a := snd x in
  let refund := U.credit (P.status source) a in
  U.consistent (P.status source) a /\
  U.complete a = P.words a + refund /\
  U.complete a <= transfers b /\
  forall visit word trap denial,
    amount visit word trap denial x + word * refund <= limit visit word trap denial b.

Lemma discount b x source :
  U.consistent (P.status source) (snd x) ->
  P.visits (snd x) <= statements b -> U.complete (snd x) <= transfers b ->
  settled b x source.
Proof.
  intros valid visits total. pose proof (U.refund _ _ valid) as costs.
  split; [assumption|]. split; [assumption|]. split; [assumption|].
  intros visit word trap denial. unfold amount,limit.
  apply N.mul_le_mono_l with (p := word) in total.
  apply N.mul_le_mono_l with (p := visit) in visits.
  rewrite costs,N.mul_add_distr_l in total. destruct (P.status (fst x)); lia.
Qed.

Theorem reduced after before :
  within after before = true ->
  (width after <= width before)%nat /\ (room after <= room before)%nat /\
  forall visit word trap denial,
    limit visit word trap denial after <= limit visit word trap denial before.
Proof.
  unfold within. rewrite !andb_true_iff,!Nat.leb_le,!N.leb_le.
  intros [[[span storage] work] calls]. split; [exact span|]. split; [exact storage|].
  intros. unfold limit. apply N.add_le_mono_r. apply N.add_le_mono; now apply N.mul_le_mono_l.
Qed.

Definition verified compact env depth code p st b source :=
  let n := width b in
  let target := link env in
  let body := lower [] code in
  let x := P.profile compact p depth target n body st [] in
  fst x = source /\
  StageRealization.outcome compact [] n source (start compact p depth target n (room b) body st) /\
  P.visits (snd x) <= statements b /\ P.words (snd x) <= transfers b /\
  settled b x source /\
  (overflow n + P.peak (snd x) <= room b)%nat /\
  (forall visit word trap denial, amount visit word trap denial x <= limit visit word trap denial b) /\
  forall base, A.C.stack <= base -> base mod 16 = 0 -> base + N.of_nat (room b) <= A.C.top ->
    P.placed compact n base (base + N.of_nat (overflow n)) (base + N.of_nat (room b)) (snd x).

Local Opaque StageStack.ready StageAuthority.framed A.checks StageWork.limit peak P.profile A.limit StageOverflow.eligible A.padded.
Local Open Scope nat_scope.

Lemma machine compact env depth code p st cost :
  let n := count compact (lower [] code) in
  StageStack.ready 256 env [] code = true ->
  peak compact 256 (link env) n (lower [] code) = Some cost ->
  StageRealization.outcome compact [] n (StageGuard.run p depth env code st [])
    (start compact p depth (link env) n (overflow n + cost) (lower [] code) st).
Proof.
  intros n ready size. unfold start. rewrite (proj2 (Nat.leb_le _ _) (Nat.le_add_r _ _)).
  eapply StageRealization.simulation; [exact ready|unfold n; rewrite StageRealization.counted; lia|exact size|lia|].
  repeat split.
  - intros i C. cbn [enter regs]. rewrite encoded, (proj2 (Nat.ltb_lt _ _) C), inverse. reflexivity.
  - intros i k E. now destruct i.
Qed.

Theorem realization compact env depth code p st b :
  estimate compact env code = Some b ->
  verified compact env depth code p st b (StageGuard.run p depth env code st []).
Proof.
  unfold estimate. cbn zeta. destruct (_ && _)%bool eqn:checked; [|discriminate].
  rewrite !andb_true_iff, Nat.leb_le in checked.
  destruct checked as [[[ready frame] eligible] narrow].
  destruct (peak _ _ _ _ _) as [size|] eqn:storage; [|discriminate].
  destruct (StageWork.limit _ _ _) as [steps|] eqn:work; [|discriminate]. injection 1 as <-.
  unfold verified. cbn zeta. cbn [width room statements transfers].
  destruct (A.selected compact _ _ _ eligible) as [ok pad].
  pose proof (P.storage compact p depth _ _ _ _ st [] _ storage ok pad) as [valid fit].
  pose proof (StageWork.bound p depth _ _ _ st [] _ work) as visits.
  rewrite <- (P.work compact p depth _ (count compact (lower [] code))) in visits.
  pose proof (A.bound compact p depth _ _ (count compact (lower [] code)) _ st [] ok) as calls.
  rewrite <- P.transfers in calls. unfold P.project in visits,calls. cbn [snd] in visits,calls.
  assert (result : fst (P.profile compact p depth (link env) (count compact (lower [] code))
      (lower [] code) st []) = StageGuard.run p depth env code st []).
  { rewrite P.exact; symmetry; exact (StageDelivery.reframe env 255 code p depth st ready frame). }
  split; [exact result|].
  split; [exact (machine compact env depth code p st size ready storage)|].
  split; [assumption|]. split; [assumption|]. split.
  { apply discount; [apply U.propagation|assumption|exact (U.bound compact p depth _ _ _ _ st [] ok)].
    right. now rewrite result. }
  split; [lia|]. split; [now apply allowance|].
  intros base low aligned high. apply P.root; try assumption; lia.
Qed.

Definition verified_pair env depth code p st a b c d source :=
  within b a = true /\ within c a = true /\ within d b = true /\ within d c = true /\
  verified false env depth code p st a source /\
  verified true env depth code p st b source /\
  verified false (dispatch env) depth (emit env code) p st c source /\
  verified true (dispatch env) depth (emit env code) p st d source /\
  (source = None <-> exists r seen prior key,
    traced depth env code st [] = Some (r,seen) /\ StageFault.first p seen = Some (prior,key) /\
    exists later e, seen = later ++ e :: prior /\ StageFault.access e = key /\
      StageGuard.clean p prior = true /\ StageGuard.permits p e = false).

Local Opaque estimate dispatch emit verified.
Theorem paired env depth code p st a b c d :
  StageDelivery.check env depth code = true -> compare env code = Some (a,b,c,d) ->
  verified_pair env depth code p st a b c d (StageGuard.run p depth env code st []).
Proof.
  intros check. unfold compare.
  destruct (estimate false env code) eqn:A0; [|discriminate].
  destruct (estimate true env code) eqn:B0; [|discriminate].
  destruct (estimate false (dispatch env) (emit env code)) eqn:C0; [|discriminate].
  destruct (estimate true (dispatch env) (emit env code)) eqn:D0; [|discriminate].
  destruct (_ && _)%bool eqn:reduced; [|discriminate]. injection 1 as <- <- <- <-.
  rewrite !andb_true_iff in reduced. destruct reduced as [[[first second] third] fourth].
  unfold verified_pair. do 4 (split; [assumption|]).
  split; [now apply realization|]. split; [now apply realization|].
  assert (both_valid : both env code depth depth = true).
  { unfold StageDelivery.check in check. rewrite !andb_true_iff in check. tauto. }
  pose proof (guarded_at _ _ _ _ p st both_valid) as same.
  split; [rewrite same; now apply realization|]. split; [rewrite same; now apply realization|].
  rewrite (StageDelivery.execution _ _ _ p st check), (proj2 (StageFault.refusal _ _ _ p st check)).
  split; intros [r [seen [prior [key [run fault]]]]]; exists r,seen,prior,key; split; [exact run| |exact run|].
  - split; [exact fault|now apply StageFault.earliest].
  - apply fault.
Qed.

Definition covered env depth rows name code p st source :=
  exists a b c d, In (name,Some (a,b,c,d)) (report env rows) /\
      verified_pair env depth code p st a b c d source.

Theorem coverage env depth annotated erased sites client path digest capacity rows name code p st :
  StageErasure.matches annotated erased sites ->
  StageExport.load erased client path digest capacity = Some rows ->
  forallb (fun row => StageDelivery.check env depth (snd row)) rows = true ->
  Forall (fun row => snd row <> None) (report env rows) ->
  find (fun row => String.eqb (fst row) name) rows = Some (name,code) ->
  covered env depth rows name code p st
    (StageErasure.observe (StageErasure.load_before annotated client path digest capacity)
      name p depth env st).
Proof.
  intros matches loaded valid all found.
  rewrite (StageErasure.projection _ _ _ _ _ _ _ matches), loaded.
  unfold StageErasure.observe. rewrite found. apply find_some in found as [member _].
  assert (hit : In (name,compare env code) (report env rows)).
  { apply in_map_iff. now exists (name,code). }
  rewrite Forall_forall in all. specialize (all _ hit). cbn [snd] in all.
  destruct (compare env code) as [[[[a b] c] d]|] eqn:row; [|contradiction].
  exists a,b,c,d. split; [assumption|].
  apply paired; [rewrite forallb_forall in valid; exact (valid _ member)|assumption].
Qed.

(* A nested read uses caller saves, two overflow regions and an aligned
   spill frame. Denial stops before both reloads. A capability trap still
   unwinds both callers. Consecutive invocations reuse the same bytes. *)
Example controls :
  let c := mkCapVal true 1 1 1 true true in
  let st := mkState (fun _ => 0%N) (fun _ => VCap c) (init_frame_slots []) (fun _ => false) in
  let op := IRCall 0 [0] 1 in
  let env offset : FuncEnv := fun f =>
    match f with
    | 0 => ([],IRFrame [SlotInt;SlotInt] (IRCall 1 [0] 1),24)
    | _ => ([],IRRead 81 0 (EConst offset),81)
    end in
  let run compact allowed off code :=
    P.profile compact (fun _ _ => allowed) 10 (env off) 24 code st [] in
  let summary x := (P.status (fst x),P.visits (snd x),P.words (snd x),P.peak (snd x)) in
  summary (run false true 0%N op) = (P.Returned,4%N,314%N,1728) /\
  summary (run true true 0%N op) = (P.Returned,4%N,242%N,1152) /\
  summary (run false true 1%N op) = (P.Trapped,4%N,310%N,1728) /\
  summary (run false false 0%N op) = (P.Stopped,4%N,155%N,1728) /\
  summary (run false true 0%N (IRSeq op op)) = (P.Returned,9%N,628%N,1728) /\
  U.credit P.Trapped (snd (run false true 1%N op)) = 4%N /\
  U.credit P.Stopped (snd (run false false 0%N op)) = 159%N /\
  U.interrupted (snd (run false false 0%N (IRSeq op op))) = 2%N /\
  amount 3 2 11 7 (run false true 1%N op) = 643%N /\
  amount 3 2 11 7 (run false false 0%N op) = 329%N /\
  within (Limits 24 1728 4 314) (Limits 24 1712 4 314) = false /\
  within (Limits 24 1728 4 314) (Limits 24 1728 4 313) = false.
Proof. vm_compute. repeat split. Qed.

(* A successful sibling has already paid its epilogue. The second call's
   nested read is refused after the first legal read, before writeback. *)
Example denied_after_return :
  let st := mkState (fun _ => 0%N) (fun _ => VCap (mkCapVal true 1 2 1 true true))
                    (init_frame_slots []) (fun _ => false) in
  let code := IRSeq (IRCall 0 [0] 1) (IRCall 2 [0] 1) in
  let env : FuncEnv := fun f =>
    match f with
    | 0 | 2 => ([],IRFrame [SlotInt;SlotInt] (IRCall (S f) [0] 1),24)
    | _ => ([],IRRead 81 0 (EConst (if Nat.eqb f 1 then 0%N else 1%N)),81)
    end in
  let policy : StageGuard.Policy := fun i _ => Nat.eqb i 1 in
  let x := P.profile false policy 10 env 24 code st [] in
  StageFault.diagnosis policy 10 env code st = Some ([Read 1 0%N],(2,None)) /\
  fst x = None /\ P.visits (snd x) = 9%N /\ P.words (snd x) = 469%N /\
  U.complete (snd x) = 628%N /\ U.interrupted (snd x) = 2%N /\ U.cleanup (snd x) = 155%N /\
  (amount 3 2 11 7 x + 2 * U.credit P.Stopped (snd x))%N = 1290%N.
Proof. vm_compute. repeat split. Qed.

End StageRoute.
