(* SPDX-License-Identifier: Apache-2.0 *)
(* Combine [optimization](native_stage0_pipeline.v#verified), [allocation](native_stage0_layout.v#lower)
   and [statement counts](native_stage0_work.v#meter) for each exported function. *)
From Stdlib Require Import Strings.String Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_trace native_stage0_guard native_stage0_depth
  native_stage0_frames native_stage0_authority native_stage0_entry native_stage0_erasure
  native_stage0_export native_stage0_pipeline native_stage0_layout native_stage0_stack native_stage0_work.
Import NativeStage0IR StagePipeline StageLayout StageTrace ListNotations.
Local Open Scope nat_scope.

Module StageDelivery.

Definition target env := link (dispatch env).
Definition output env code := lower [] (emit env code).

Definition check env d code :=
  both env code d d &&
  StageStack.ready 256 (dispatch env) [] (emit env code) &&
  StageAuthority.framed (output env code) &&
  wf_purecap_frame [] (output env code) &&
  StageDepth.within (target env) (output env code) d.

Record Budget := Bounds {
  prior_bytes : nat; final_bytes : nat;
  prior_visits : N; final_visits : N
}.

Definition measure env code :=
  match StageFrames.peak env reserve 256 code, StageFrames.peak (target env) bytes 256 (output env code),
        StageWork.limit 256 env code, StageWork.limit 256 (target env) (output env code) with
  | Some x, Some y, Some i, Some j =>
    if (y <=? x) && (j <=? i)%N then Some (Bounds x y i j) else None
  | _, _, _, _ => None
  end.

Definition report env d (rows : list (string * IRStmt)) :=
  map (fun '(name,code) => (name, if check env d code then measure env code else None)) rows.

Theorem individual env d rows name b :
  In (name,Some b) (report env d rows) ->
  exists code, In (name,code) rows /\ check env d code = true /\ measure env code = Some b.
Proof.
  unfold report. rewrite in_map_iff. intros [[label code] [E H]].
  destruct (check env d code) eqn:C; [|discriminate]. injection E as -> B. now exists code.
Qed.

Lemma accepted env d rows :
  Forall (fun row => snd row <> None) (report env d rows) ->
  forallb (fun row => check env d (snd row)) rows = true.
Proof.
  rewrite Forall_forall, forallb_forall. intros all [name code] H.
  unfold report in all. specialize (all _ (in_map _ _ _ H)).
  cbn [snd] in *. now destruct (check env d code).
Qed.

Local Opaque wf_purecap_frame StageDepth.within
  StageFrames.peak StageWork.limit dispatch emit.

Theorem resources env code b p depth st :
  measure env code = Some b ->
  final_bytes b <= prior_bytes b /\ (final_visits b <= prior_visits b)%N /\
  StageFrames.active (target env) bytes (output env code) (final_bytes b) /\
  StageFrames.fits env reserve depth (prior_bytes b) code st = true /\
  StageFrames.fits (target env) bytes depth (final_bytes b) (output env code) st = true /\
  (snd (StageWork.meter p depth env code st []) <= prior_visits b)%N /\
  (snd (StageWork.meter p depth (target env) (output env code) st []) <= final_visits b)%N.
Proof.
  unfold measure.
  destruct (StageFrames.peak env reserve 256 code) as [x|] eqn:A; [|discriminate].
  destruct (StageFrames.peak (target env) bytes 256 (output env code)) as [y|] eqn:B; [|discriminate].
  destruct (StageWork.limit 256 env code) as [i|] eqn:C; [|discriminate].
  destruct (StageWork.limit 256 (target env) (output env code)) as [j|] eqn:D; [|discriminate].
  destruct (_ && _)%bool eqn:cmp; [|discriminate]. injection 1 as <-.
  apply andb_true_iff in cmp as [X Y]. apply Nat.leb_le in X. apply N.leb_le in Y.
  cbn [prior_bytes final_bytes prior_visits final_visits]. repeat split; try assumption.
  - eapply StageFrames.attained. exact B.
  - eapply StageFrames.sufficient; [exact A|lia].
  - eapply StageFrames.sufficient; [exact B|lia].
  - eapply StageWork.bound. exact C.
  - eapply StageWork.bound. exact D.
Qed.

Lemma reframe env search code p d st :
  StageStack.ready (S search) env [] code = true ->
  StageAuthority.framed (lower [] code) = true ->
  StageGuard.run p d env code st [] =
  StageGuard.run p d (link env) (lower [] code) st [].
Proof.
  destruct code; try discriminate.
  intros H _. now apply (StageStack.guarded _ _ _ search).
Qed.

Theorem execution env d code p st :
  check env d code = true ->
  StageGuard.run p d env code st [] =
  StageGuard.run p d (target env) (output env code) st [].
Proof.
  unfold check. rewrite !andb_true_iff. intros [[[[B valid] frame] _] _].
  rewrite (guarded_at _ _ _ _ _ _ B).
  exact (reframe (dispatch env) 255 (emit env code) p d st valid frame).
Qed.

Theorem invoke env d code origin history args ranges slots :
  check env d code = true ->
  StageEntry.invoke origin history args ranges slots d env code =
  StageEntry.invoke origin history args ranges slots d (target env) (output env code).
Proof.
  intro H. unfold StageEntry.invoke, StageGuard.execute. rewrite (execution _ _ _ _ _ H).
  unfold check, both, StagePipeline.check in H. rewrite !andb_true_iff in H.
  destruct H as [[[[[[[[[[src _] _] _] _] _] _] _] dst] _] _]. now rewrite src, dst.
Qed.

Theorem publication env d code origin history args ranges slots r seen :
  check env d code = true ->
  StageEntry.invoke origin history args ranges slots d (target env) (output env code) = Some (r,seen) ->
  let st := StageEntry.initial origin history args ranges slots in
  let final := res_state r in
  eval_stage0 d env code st = Some r /\
  st_slots final = slots /\ st_loans final = StageEntry.held ranges /\
  (forall i, val_bounded_by_roots (StageEntry.roots args) (st_regs final i)) /\
  Forall (StageAuthority.licensed (StageEntry.roots args)) seen /\
  exists after,
    StageAuthority.record origin (fun a => a) (StageEntry.held ranges) history seen = Some after /\
    StageAuthority.represents (StageEntry.roots args) origin after (st_mem final) /\
    StageAuthority.preserved (StageEntry.roots args) origin history after /\
    forall base len i, In (base,len) ranges -> base <= i < base + len ->
      StageAuthority.B.last_write after (StageAuthority.address origin i) =
      StageAuthority.B.last_write history (StageAuthority.address origin i).
Proof.
  intro H. rewrite <- (invoke _ _ _ _ _ _ _ _ H). apply StageEntry.publication.
Qed.

Definition image env (rows : list (string * IRStmt)) :=
  map (fun '(name,code) => (name,output env code)) rows.

Theorem exports env d annotated erased sites client path digest capacity rows name p st :
  StageErasure.matches annotated erased sites ->
  StageExport.load erased client path digest capacity = Some rows ->
  forallb (fun row => check env d (snd row)) rows = true ->
  StageErasure.observe (StageErasure.load_before annotated client path digest capacity) name p d env st =
  StageErasure.observe (Some (image env rows)) name p d (target env) st.
Proof.
  intros E L. rewrite (StageErasure.projection _ _ _ _ _ _ _ E), L.
  clear E L. unfold StageErasure.observe, image.
  induction rows as [|[label code] rows IH]; [reflexivity|].
  cbn [find forallb map fst snd]. rewrite andb_true_iff. intros [this rest].
  destruct (String.eqb label name); [now apply execution|now apply IH].
Qed.

End StageDelivery.
