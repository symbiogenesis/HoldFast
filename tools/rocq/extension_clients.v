(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool NArith.BinNat Lia.
Import ListNotations.
Require Import handler_async_laws mutation_cell_laws.

(* Combined handler embedding (Q25bg), scalar-counter mutation client (Q25bi), *)
(* and cell-protocol snapshot invalidation (Q25bl) proofs for                 *)
(* [handlers-async](../../docs/extensions/handlers-async.md#proof-and-admission-obligations) *)
(* and [interior-mutability](../../docs/extensions/interior-mutability.md#qualification-cases-and-rejection-neighbors). *)
Module ExtensionClients.

(* ================================================================= *)
(* Part 1: Q25bg Combined Handler Embedding (HA-combined-embedding)  *)
(* ================================================================= *)

Inductive CombinedFeature : Type :=
| FeatSyncCore
| FeatOneShotHandler
| FeatSequentialHelper
| FeatStructuredChild
| FeatMultiShotClone
| FeatShallowRehandle
| FeatUnboundedLoop.

Definition feature_supported (f : CombinedFeature) : bool :=
  match f with
  | FeatSyncCore => true
  | FeatOneShotHandler => true
  | FeatSequentialHelper => true
  | FeatStructuredChild => true
  | FeatMultiShotClone => false
  | FeatShallowRehandle => false
  | FeatUnboundedLoop => false
  end.

Inductive HandlerDisposition : Type :=
| DispNoSuspend
| DispResumeOnce (d_reply : list HandlerAsyncLaws.ResItem)
| DispDisposeZeroShot.

Record CombinedEmbeddingSite : Type := mkCombinedEmbeddingSite {
  ces_uses_actual_carrier : bool;
  ces_features : list CombinedFeature;
  ces_disposition : HandlerDisposition;
  ces_delta_in : list HandlerAsyncLaws.ResItem;
  ces_delta_run : list HandlerAsyncLaws.ResItem;
  ces_delta_k : list HandlerAsyncLaws.ResItem;
  ces_delta_frame : list HandlerAsyncLaws.ResItem;
  ces_inv_handle : HandlerAsyncLaws.Handle;
  ces_arg_loans_active : bool;
  ces_bounds : HandlerAsyncLaws.TaskBoundSpec;
  ces_b_terminal_declared : nat;
}.

Inductive EmbeddingRejection : Type :=
| RejectAdapterOnlyCapture
| RejectUnsupportedSubstitute
| RejectCarrierSeparation
| RejectContinuationProtocol
| RejectInsufficientBound.

Inductive EmbeddingResult : Type :=
| EmbedAccepted
    (returned : list HandlerAsyncLaws.ResItem)
    (sync_core_equivalent : bool)
| EmbedRejected (reason : EmbeddingRejection).

Definition res_item_eqb (a b : HandlerAsyncLaws.ResItem) : bool :=
  match a, b with
  | HandlerAsyncLaws.RKSharedCap c1, HandlerAsyncLaws.RKSharedCap c2 => Nat.eqb c1 c2
  | HandlerAsyncLaws.RKPinnedLoan id1, HandlerAsyncLaws.RKPinnedLoan id2 => Nat.eqb id1 id2
  | HandlerAsyncLaws.RKOwnedPacket id1 e1, HandlerAsyncLaws.RKOwnedPacket id2 e2 =>
      Nat.eqb id1 id2 && Bool.eqb e1 e2
  | HandlerAsyncLaws.RKUniqueToken id1, HandlerAsyncLaws.RKUniqueToken id2 => Nat.eqb id1 id2
  | HandlerAsyncLaws.RKMandatoryVerdict id1, HandlerAsyncLaws.RKMandatoryVerdict id2 => Nat.eqb id1 id2
  | _, _ => false
  end.

Fixpoint res_list_eqb (xs ys : list HandlerAsyncLaws.ResItem) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xr, y :: yr => res_item_eqb x y && res_list_eqb xr yr
  | _, _ => false
  end.

Fixpoint nodup_nat_b (xs : list nat) : bool :=
  match xs with
  | [] => true
  | x :: rest => negb (MutationCellLaws.mem_nat x rest) && nodup_nat_b rest
  end.

Definition wf_delta_b (d : list HandlerAsyncLaws.ResItem) : bool :=
  nodup_nat_b (HandlerAsyncLaws.exclusive_ids d).

Definition disjoint_delta_b (d1 d2 : list HandlerAsyncLaws.ResItem) : bool :=
  let ids2 := HandlerAsyncLaws.exclusive_ids d2 in
  forallb (fun x => negb (MutationCellLaws.mem_nat x ids2)) (HandlerAsyncLaws.exclusive_ids d1).

Lemma res_item_eqb_eq : forall a b,
  res_item_eqb a b = true <-> a = b.
Proof.
  intros a b. destruct a, b; cbn;
    try (split; intro H; [discriminate | discriminate]).
  - rewrite Nat.eqb_eq. split; intro H; [subst; reflexivity | inversion H; reflexivity].
  - rewrite Nat.eqb_eq. split; intro H; [subst; reflexivity | inversion H; reflexivity].
  - rewrite andb_true_iff, Nat.eqb_eq, Bool.eqb_true_iff.
    split; intro H; [destruct H; subst; reflexivity | inversion H; split; reflexivity].
  - rewrite Nat.eqb_eq. split; intro H; [subst; reflexivity | inversion H; reflexivity].
  - rewrite Nat.eqb_eq. split; intro H; [subst; reflexivity | inversion H; reflexivity].
Qed.

Lemma res_list_eqb_eq : forall xs ys,
  res_list_eqb xs ys = true <-> xs = ys.
Proof.
  intro xs. induction xs as [| x xr IH]; intros [| y yr]; cbn.
  - split; intro; reflexivity.
  - split; intro H; discriminate.
  - split; intro H; discriminate.
  - rewrite andb_true_iff, res_item_eqb_eq, IH.
    split; intro H.
    + destruct H as [Hx Hrest]; subst; reflexivity.
    + inversion H; split; reflexivity.
Qed.

Lemma nodup_nat_b_sound : forall xs,
  nodup_nat_b xs = true -> NoDup xs.
Proof.
  intro xs. induction xs as [| x rest IH]; cbn; intro H.
  - constructor.
  - apply andb_prop in H as [Hnot Hrest].
    constructor.
    + intro Hin. apply MutationCellLaws.mem_nat_In in Hin.
      rewrite Hin in Hnot. discriminate.
    + exact (IH Hrest).
Qed.

Lemma wf_delta_b_sound : forall d,
  wf_delta_b d = true -> HandlerAsyncLaws.wf_delta d.
Proof.
  intros d H. exact (nodup_nat_b_sound _ H).
Qed.

Lemma disjoint_delta_b_sound : forall d1 d2,
  disjoint_delta_b d1 d2 = true -> HandlerAsyncLaws.disjoint_delta d1 d2.
Proof.
  intros d1 d2 H x Hx Hy.
  unfold disjoint_delta_b in H.
  rewrite forallb_forall in H.
  specialize (H x Hx).
  apply MutationCellLaws.mem_nat_In in Hy.
  rewrite Hy in H. discriminate.
Qed.

Lemma dispose_item_ids : forall r,
  (HandlerAsyncLaws.exclusive_ids (HandlerAsyncLaws.dispose_item r) = [] \/
   HandlerAsyncLaws.exclusive_ids (HandlerAsyncLaws.dispose_item r) =
   HandlerAsyncLaws.exclusive_ids [r]).
Proof.
  intro r. destruct r; cbn; auto.
Qed.

Lemma dispose_delta_ids_subset : forall d x,
  In x (HandlerAsyncLaws.exclusive_ids (HandlerAsyncLaws.dispose_delta d)) ->
  In x (HandlerAsyncLaws.exclusive_ids d).
Proof.
  intro d. induction d as [| r rest IH]; cbn; [intros x H; contradiction |].
  intros x Hin.
  rewrite HandlerAsyncLaws.exclusive_ids_app in Hin.
  apply in_app_or in Hin. destruct Hin as [Hr | Hrest].
  - destruct (dispose_item_ids r) as [Hnil | Heq].
    + rewrite Hnil in Hr. contradiction.
    + rewrite Heq in Hr. destruct r; cbn in *; try contradiction;
        (destruct Hr as [Heqx | Hfalse]; [subst; left; reflexivity | contradiction]).
  - destruct r; cbn; try (right; exact (IH x Hrest)); exact (IH x Hrest).
Qed.

Lemma dispose_delta_preserves_wf : forall d,
  HandlerAsyncLaws.wf_delta d ->
  HandlerAsyncLaws.wf_delta (HandlerAsyncLaws.dispose_delta d).
Proof.
  intro d. unfold HandlerAsyncLaws.wf_delta.
  induction d as [| r rest IH]; cbn; [intro H; exact H |].
  intro Hnd.
  rewrite HandlerAsyncLaws.exclusive_ids_app.
  destruct r; cbn in *.
  - exact (IH Hnd).
  - inversion Hnd; subst. exact (IH H2).
  - inversion Hnd; subst. constructor.
    + intro Hin. apply H1. exact (dispose_delta_ids_subset rest id Hin).
    + exact (IH H2).
  - inversion Hnd; subst. constructor.
    + intro Hin. apply H1. exact (dispose_delta_ids_subset rest id Hin).
    + exact (IH H2).
  - inversion Hnd; subst. exact (IH H2).
Qed.

Lemma wf_delta_join_disjoint : forall d1 d2 d3,
  HandlerAsyncLaws.wf_delta d1 ->
  HandlerAsyncLaws.wf_delta d2 ->
  HandlerAsyncLaws.wf_delta d3 ->
  HandlerAsyncLaws.disjoint_delta d1 d2 ->
  HandlerAsyncLaws.disjoint_delta d1 d3 ->
  HandlerAsyncLaws.disjoint_delta d2 d3 ->
  HandlerAsyncLaws.wf_delta (d1 ++ d2 ++ d3).
Proof.
  intros d1 d2 d3 H1 H2 H3 H12 H13 H23.
  unfold HandlerAsyncLaws.wf_delta, HandlerAsyncLaws.disjoint_delta in *.
  repeat rewrite HandlerAsyncLaws.exclusive_ids_app.
  apply HandlerAsyncLaws.nodup_app_join; [exact H1 | |].
  - apply HandlerAsyncLaws.nodup_app_join; [exact H2 | exact H3 | exact H23].
  - intros x Hx H23x.
    apply in_app_or in H23x. destruct H23x as [H2x | H3x].
    + exact (H12 x Hx H2x).
    + exact (H13 x Hx H3x).
Qed.

Definition check_combined_embedding (site : CombinedEmbeddingSite) : EmbeddingResult :=
  if negb (ces_uses_actual_carrier site) then
    EmbedRejected RejectAdapterOnlyCapture
  else if negb (forallb feature_supported (ces_features site)) then
    EmbedRejected RejectUnsupportedSubstitute
  else if negb (wf_delta_b (ces_delta_in site) &&
                res_list_eqb (ces_delta_in site)
                  (ces_delta_run site ++ ces_delta_k site ++ ces_delta_frame site)) then
    EmbedRejected RejectCarrierSeparation
  else if negb (Nat.leb (HandlerAsyncLaws.b_terminal_min (ces_bounds site))
                        (ces_b_terminal_declared site)) then
    EmbedRejected RejectInsufficientBound
  else
    match ces_disposition site with
    | DispNoSuspend =>
        if res_list_eqb (ces_delta_k site) [] && negb (ces_arg_loans_active site) then
          EmbedAccepted (ces_delta_run site ++ ces_delta_frame site) true
        else
          EmbedRejected RejectContinuationProtocol
    | DispResumeOnce d_reply =>
        let k0 := HandlerAsyncLaws.capture_cont
          (ces_delta_k site) (ces_inv_handle site) (ces_arg_loans_active site) in
        if wf_delta_b d_reply &&
           disjoint_delta_b (ces_delta_run site ++ ces_delta_frame site) d_reply &&
           disjoint_delta_b (ces_delta_k site) d_reply then
          match HandlerAsyncLaws.resume_cont k0 d_reply with
          | None => EmbedRejected RejectContinuationProtocol
          | Some (_, out_res) =>
              EmbedAccepted (ces_delta_run site ++ out_res ++ ces_delta_frame site) false
          end
        else
          EmbedRejected RejectCarrierSeparation
    | DispDisposeZeroShot =>
        let k0 := HandlerAsyncLaws.capture_cont
          (ces_delta_k site) (ces_inv_handle site) (ces_arg_loans_active site) in
        match HandlerAsyncLaws.dispose_cont k0 with
        | None => EmbedRejected RejectContinuationProtocol
        | Some (_, disp_res) =>
            EmbedAccepted (ces_delta_run site ++ disp_res ++ ces_delta_frame site) false
        end
    end.

Theorem combined_handler_embedding_sound :
  forall site returned sync_eq,
    check_combined_embedding site = EmbedAccepted returned sync_eq ->
    ces_uses_actual_carrier site = true /\
    Forall (fun f => feature_supported f = true) (ces_features site) /\
    HandlerAsyncLaws.delta_split
      (ces_delta_in site) (ces_delta_run site) (ces_delta_k site) (ces_delta_frame site) /\
    HandlerAsyncLaws.wf_delta returned /\
    (forall c, HandlerAsyncLaws.ExecPathCost (ces_bounds site) c ->
      c <= ces_b_terminal_declared site) /\
    (sync_eq = true ->
      ces_delta_k site = [] /\ returned = ces_delta_run site ++ ces_delta_frame site).
Proof.
  intros site returned sync_eq Hacc.
  unfold check_combined_embedding in Hacc.
  destruct (ces_uses_actual_carrier site) eqn:Hcar; [| discriminate].
  destruct (forallb feature_supported (ces_features site)) eqn:Hfeat; [| discriminate].
  destruct (wf_delta_b (ces_delta_in site) &&
            res_list_eqb (ces_delta_in site)
              (ces_delta_run site ++ ces_delta_k site ++ ces_delta_frame site)) eqn:Hsplit;
    [| discriminate].
  apply andb_prop in Hsplit as [Hwf_b Heq_b].
  apply wf_delta_b_sound in Hwf_b.
  apply res_list_eqb_eq in Heq_b.
  assert (Hds : HandlerAsyncLaws.delta_split
    (ces_delta_in site) (ces_delta_run site) (ces_delta_k site) (ces_delta_frame site)).
  { split; [exact Hwf_b | exact Heq_b]. }
  destruct (Nat.leb (HandlerAsyncLaws.b_terminal_min (ces_bounds site))
                    (ces_b_terminal_declared site)) eqn:Hbd; [| discriminate].
  apply Nat.leb_le in Hbd.
  assert (Hbound : forall c, HandlerAsyncLaws.ExecPathCost (ces_bounds site) c ->
    c <= ces_b_terminal_declared site).
  { intros c Hpath.
    exact (proj1 HandlerAsyncLaws.ha_terminal_bound_sound (ces_bounds site) (ces_b_terminal_declared site) c Hbd Hpath). }
  assert (Hforall : Forall (fun f => feature_supported f = true) (ces_features site)).
  { apply Forall_forall. intros f Hf.
    rewrite forallb_forall in Hfeat. exact (Hfeat f Hf). }
  destruct (ces_disposition site) as [| d_reply |].
  - destruct (res_list_eqb (ces_delta_k site) [] && negb (ces_arg_loans_active site)) eqn:Hns;
      [| discriminate].
    apply andb_prop in Hns as [Hk_empty _].
    apply res_list_eqb_eq in Hk_empty.
    inversion Hacc; subst; clear Hacc.
    destruct (HandlerAsyncLaws.ha_capture_preserves_separation
      (ces_delta_in site) (ces_delta_run site) (ces_delta_k site) (ces_delta_frame site) []
      Hds) as [Hwfrun [_ [Hwfframe [_ [Hdisj_rf _]]]]];
      [unfold HandlerAsyncLaws.wf_delta; cbn; constructor
      | intros x _ Hin; contradiction
      | intros x _ Hin; contradiction |].
    repeat split; try assumption; try reflexivity.
    unfold HandlerAsyncLaws.wf_delta.
    rewrite HandlerAsyncLaws.exclusive_ids_app.
    apply HandlerAsyncLaws.nodup_app_join; assumption.
  - destruct (wf_delta_b d_reply &&
              disjoint_delta_b (ces_delta_run site ++ ces_delta_frame site) d_reply &&
              disjoint_delta_b (ces_delta_k site) d_reply) eqn:Hrep; [| discriminate].
    apply andb_prop in Hrep as [Hrep1 Hdisj_kr_b].
    apply andb_prop in Hrep1 as [Hwfr_b Hdisj_rf_b].
    apply wf_delta_b_sound in Hwfr_b.
    apply disjoint_delta_b_sound in Hdisj_rf_b.
    apply disjoint_delta_b_sound in Hdisj_kr_b.
    destruct (HandlerAsyncLaws.resume_cont
      (HandlerAsyncLaws.capture_cont (ces_delta_k site) (ces_inv_handle site) (ces_arg_loans_active site))
      d_reply) as [[k' out_res] |] eqn:Hres; [| discriminate].
    inversion Hacc; subst; clear Hacc.
    destruct (HandlerAsyncLaws.ha_oneshot_consumes_once _ _ _ _ [] Hres) as [_ [_ [_ [Hout _]]]].
    cbn in Hout. subst out_res.
    destruct (HandlerAsyncLaws.ha_capture_preserves_separation
      (ces_delta_in site) (ces_delta_run site) (ces_delta_k site) (ces_delta_frame site) d_reply
      Hds Hwfr_b Hdisj_rf_b Hdisj_kr_b) as [_ [_ [_ [_ [_ [_ Hwf_all]]]]]].
    split; [reflexivity |].
    split; [exact Hforall |].
    split; [exact Hds |].
    split.
    + unfold HandlerAsyncLaws.wf_delta in *.
      rewrite <- app_assoc.
      exact Hwf_all.
    + split; [exact Hbound | intro Hdisc; discriminate].
  - destruct (HandlerAsyncLaws.dispose_cont
      (HandlerAsyncLaws.capture_cont (ces_delta_k site) (ces_inv_handle site) (ces_arg_loans_active site)))
      as [[k' disp_res] |] eqn:Hdisp; [| discriminate].
    inversion Hacc; subst; clear Hacc.
    unfold HandlerAsyncLaws.dispose_cont in Hdisp. cbn in Hdisp.
    destruct (ces_arg_loans_active site); [discriminate |].
    inversion Hdisp; subst; clear Hdisp.
    destruct (HandlerAsyncLaws.ha_capture_preserves_separation
      (ces_delta_in site) (ces_delta_run site) (ces_delta_k site) (ces_delta_frame site) []
      Hds) as [Hwfrun [Hwfk [Hwfframe [Hdisj_rk [Hdisj_rf [Hdisj_kf _]]]]]];
      [unfold HandlerAsyncLaws.wf_delta; cbn; constructor
      | intros x _ Hin; contradiction
      | intros x _ Hin; contradiction |].
    assert (Hwf_disp : HandlerAsyncLaws.wf_delta (HandlerAsyncLaws.dispose_delta (ces_delta_k site))).
    { exact (dispose_delta_preserves_wf _ Hwfk). }
    assert (Hdisj_r_disp : HandlerAsyncLaws.disjoint_delta
      (ces_delta_run site) (HandlerAsyncLaws.dispose_delta (ces_delta_k site))).
    { intros x Hxr Hxd. apply (Hdisj_rk x Hxr). exact (dispose_delta_ids_subset _ x Hxd). }
    assert (Hdisj_disp_f : HandlerAsyncLaws.disjoint_delta
      (HandlerAsyncLaws.dispose_delta (ces_delta_k site)) (ces_delta_frame site)).
    { intros x Hxd Hxf. apply (Hdisj_kf x); [exact (dispose_delta_ids_subset _ x Hxd) | exact Hxf]. }
    split; [reflexivity |].
    split; [exact Hforall |].
    split; [exact Hds |].
    split; [exact (wf_delta_join_disjoint _ _ _ Hwfrun Hwf_disp Hwfframe Hdisj_r_disp Hdisj_rf Hdisj_disp_f) |].
    split; [exact Hbound | intro Hdisc; discriminate].
Qed.

Theorem combined_handler_preserves_returned_resources :
  forall site returned sync_eq,
    check_combined_embedding site = EmbedAccepted returned sync_eq ->
    HandlerAsyncLaws.wf_delta returned /\
    (match ces_disposition site with
     | DispNoSuspend =>
         returned = ces_delta_run site ++ ces_delta_frame site
     | DispResumeOnce d_reply =>
         returned = ces_delta_run site ++ (ces_delta_k site ++ d_reply) ++ ces_delta_frame site /\
         (exists k' out,
            HandlerAsyncLaws.resume_cont
              (HandlerAsyncLaws.capture_cont (ces_delta_k site) (ces_inv_handle site) (ces_arg_loans_active site))
              d_reply = Some (k', out) /\
            HandlerAsyncLaws.k_consumed k' = true /\
            HandlerAsyncLaws.resume_cont k' [] = None)
     | DispDisposeZeroShot =>
         exists k' disp,
           HandlerAsyncLaws.dispose_cont
             (HandlerAsyncLaws.capture_cont (ces_delta_k site) (ces_inv_handle site) (ces_arg_loans_active site))
             = Some (k', disp) /\
           returned = ces_delta_run site ++ disp ++ ces_delta_frame site /\
           HandlerAsyncLaws.has_pending_erasure disp = false /\
           HandlerAsyncLaws.has_pending_verdicts disp = false /\
           HandlerAsyncLaws.has_active_loans disp = false
     end).
Proof.
  intros site returned sync_eq Hacc.
  pose proof (combined_handler_embedding_sound site returned sync_eq Hacc) as
    [_ [_ [_ [Hwf [_ Hsync]]]]].
  split; [exact Hwf |].
  unfold check_combined_embedding in Hacc.
  destruct (ces_uses_actual_carrier site); [| discriminate].
  destruct (forallb feature_supported (ces_features site)); [| discriminate].
  destruct (wf_delta_b (ces_delta_in site) &&
            res_list_eqb (ces_delta_in site)
              (ces_delta_run site ++ ces_delta_k site ++ ces_delta_frame site)); [| discriminate].
  destruct (Nat.leb (HandlerAsyncLaws.b_terminal_min (ces_bounds site))
                    (ces_b_terminal_declared site)); [| discriminate].
  destruct (ces_disposition site) as [| d_reply |].
  - destruct (res_list_eqb (ces_delta_k site) [] && negb (ces_arg_loans_active site)); [| discriminate].
    inversion Hacc; subst. reflexivity.
  - destruct (wf_delta_b d_reply &&
              disjoint_delta_b (ces_delta_run site ++ ces_delta_frame site) d_reply &&
              disjoint_delta_b (ces_delta_k site) d_reply); [| discriminate].
    destruct (HandlerAsyncLaws.resume_cont
      (HandlerAsyncLaws.capture_cont (ces_delta_k site) (ces_inv_handle site) (ces_arg_loans_active site))
      d_reply) as [[k' out_res] |] eqn:Hres; [| discriminate].
    inversion Hacc; subst; clear Hacc.
    destruct (HandlerAsyncLaws.ha_oneshot_consumes_once _ _ _ _ [] Hres)
      as [_ [_ [Hcons [Hout [Hnone _]]]]].
    cbn in Hout.
    split; [rewrite Hout; reflexivity |].
    exists k', out_res. repeat split; assumption.
  - destruct (HandlerAsyncLaws.dispose_cont
      (HandlerAsyncLaws.capture_cont (ces_delta_k site) (ces_inv_handle site) (ces_arg_loans_active site)))
      as [[k' disp] |] eqn:Hdisp; [| discriminate].
    inversion Hacc; subst; clear Hacc.
    destruct (HandlerAsyncLaws.ha_zero_shot_dispose_clears_duties _ _ _ [] Hdisp)
      as [_ [He [Hv [Hl _]]]].
    exists k', disp. repeat split; assumption.
Qed.

Theorem adapter_only_capture_refused :
  forall site,
    ces_uses_actual_carrier site = false ->
    check_combined_embedding site = EmbedRejected RejectAdapterOnlyCapture.
Proof.
  intros site Hfalse.
  unfold check_combined_embedding.
  rewrite Hfalse. reflexivity.
Qed.

Theorem unsupported_substitute_refused :
  forall site f,
    ces_uses_actual_carrier site = true ->
    In f (ces_features site) ->
    feature_supported f = false ->
    check_combined_embedding site = EmbedRejected RejectUnsupportedSubstitute.
Proof.
  intros site f Hcar Hin Hunsup.
  unfold check_combined_embedding.
  rewrite Hcar. cbn.
  assert (Hfa : forallb feature_supported (ces_features site) = false).
  { destruct (forallb feature_supported (ces_features site)) eqn:Hall; [| reflexivity].
    rewrite forallb_forall in Hall.
    specialize (Hall f Hin). rewrite Hunsup in Hall. discriminate. }
  rewrite Hfa. reflexivity.
Qed.

(* ================================================================= *)
(* Part 2: Q25bi Combined Scalar-Counter Mutation Client (MUT-CLIENT)*)
(* ================================================================= *)

Record ClientChild : Type := mkClientChild {
  mc_child_id : nat;
  mc_req_id : nat;
  mc_amount : N;
  mc_phase : HandlerAsyncLaws.CommitPhase;
  mc_cancelled : bool;
  mc_joined : bool;
  mc_has_token : bool;
}.

Record MutClientState : Type := mkMutClientState {
  mcs_cell : MutationCellLaws.CountCellState;
  mcs_children : list ClientChild;
  mcs_buffer_reused : bool;
}.

Fixpoint find_child (cid : nat) (xs : list ClientChild) : option ClientChild :=
  match xs with
  | [] => None
  | ch :: rest => if Nat.eqb (mc_child_id ch) cid then Some ch else find_child cid rest
  end.

Fixpoint update_child (cid : nat) (fn : ClientChild -> ClientChild) (xs : list ClientChild)
  : list ClientChild :=
  match xs with
  | [] => []
  | ch :: rest =>
      if Nat.eqb (mc_child_id ch) cid then fn ch :: rest
      else ch :: update_child cid fn rest
  end.

Definition mc_all_joined (xs : list ClientChild) : bool :=
  forallb mc_joined xs.

Definition mc_commit_child
  (st : MutClientState)
  (cid : nat)
  (h : MutationCellLaws.CountHandle)
  : option MutClientState :=
  match find_child cid (mcs_children st) with
  | None => None
  | Some ch =>
      match mc_phase ch, mc_cancelled ch, mc_has_token ch with
      | HandlerAsyncLaws.PhasePreCommit, false, true =>
          match MutationCellLaws.cc_commit_add (mcs_cell st) h (mc_req_id ch) with
          | None => None
          | Some cc' =>
              let ch' := mkClientChild
                (mc_child_id ch) (mc_req_id ch) (mc_amount ch)
                HandlerAsyncLaws.PhaseCommitted false (mc_joined ch) false in
              Some (mkMutClientState cc' (update_child cid (fun _ => ch') (mcs_children st)) false)
          end
      | _, _, _ => None
      end
  end.

Definition mc_cancel_child
  (st : MutClientState)
  (cid : nat)
  : HandlerAsyncLaws.CancelControlReply * MutClientState :=
  match find_child cid (mcs_children st) with
  | None => (HandlerAsyncLaws.CtrlNotLive, st)
  | Some ch =>
      match mc_phase ch with
      | HandlerAsyncLaws.PhasePreCommit =>
          match MutationCellLaws.cc_cancel_precommit (mcs_cell st) (mc_req_id ch) with
          | None => (HandlerAsyncLaws.CtrlNotLive, st)
          | Some cc' =>
              let ch' := mkClientChild
                (mc_child_id ch) (mc_req_id ch) (mc_amount ch)
                HandlerAsyncLaws.PhaseTerminal true (mc_joined ch) false in
              (HandlerAsyncLaws.CtrlCancelCancelled,
               mkMutClientState cc' (update_child cid (fun _ => ch') (mcs_children st)) (mcs_buffer_reused st))
          end
      | HandlerAsyncLaws.PhaseCommitted =>
          (HandlerAsyncLaws.CtrlTooLate, st)
      | HandlerAsyncLaws.PhaseTerminal =>
          (HandlerAsyncLaws.CtrlNotLive, st)
      end
  end.

Definition mc_join_child (st : MutClientState) (cid : nat) : option MutClientState :=
  match find_child cid (mcs_children st) with
  | None => None
  | Some ch =>
      match mc_phase ch with
      | HandlerAsyncLaws.PhaseCommitted | HandlerAsyncLaws.PhaseTerminal =>
          let ch' := mkClientChild
            (mc_child_id ch) (mc_req_id ch) (mc_amount ch)
            (mc_phase ch) (mc_cancelled ch) true (mc_has_token ch) in
          Some (mkMutClientState (mcs_cell st) (update_child cid (fun _ => ch') (mcs_children st)) (mcs_buffer_reused st))
      | HandlerAsyncLaws.PhasePreCommit => None
      end
  end.

Definition mc_reuse_parent (st : MutClientState) : option MutClientState :=
  if mc_all_joined (mcs_children st) &&
     MutationCellLaws.is_empty_list (MutationCellLaws.cc_tokens (mcs_cell st))
  then Some (mkMutClientState (mcs_cell st) (mcs_children st) true)
  else None.

Definition mc_quiescent_retire (st : MutClientState) : option MutClientState :=
  if negb (mc_all_joined (mcs_children st)) then None
  else
    match MutationCellLaws.cc_retire_generation (mcs_cell st) with
    | None => None
    | Some cc' => Some (mkMutClientState cc' [] true)
    end.

Theorem mut_client_linearization_sound :
  forall cid cgen (old n1 n2 : N) req1 req2 idx1 idx2,
    req1 <> req2 ->
    (old + n1 + n2 <= MutationCellLaws.U64_MAX)%N ->
    let cc0 := MutationCellLaws.mkCountCellState cid cgen old [] true in
    let h1 := MutationCellLaws.mkCountHandle cid cgen idx1 in
    let h2 := MutationCellLaws.mkCountHandle cid cgen idx2 in
    exists cc_i1 cc_i2 cc_a1 cc_a2 cc_b1 cc_b2 cc_ret,
      MutationCellLaws.cc_issue_allowance cc0 req1 n1 = Some cc_i1 /\
      MutationCellLaws.cc_issue_allowance cc_i1 req2 n2 = Some cc_i2 /\
      MutationCellLaws.count_cell_inv cc_i2 /\
      (MutationCellLaws.cc_committed cc_i2 + MutationCellLaws.outstanding_sum (MutationCellLaws.cc_tokens cc_i2) =
       old + n1 + n2)%N /\
      MutationCellLaws.cc_commit_add cc_i2 h1 req1 = Some cc_a1 /\
      MutationCellLaws.cc_commit_add cc_a1 h2 req2 = Some cc_a2 /\
      MutationCellLaws.count_cell_inv cc_a1 /\
      MutationCellLaws.count_cell_inv cc_a2 /\
      MutationCellLaws.cc_committed cc_a1 = (old + n1)%N /\
      MutationCellLaws.cc_committed cc_a2 = ((old + n1) + n2)%N /\
      MutationCellLaws.cc_commit_add cc_i2 h2 req2 = Some cc_b1 /\
      MutationCellLaws.cc_commit_add cc_b1 h1 req1 = Some cc_b2 /\
      MutationCellLaws.count_cell_inv cc_b1 /\
      MutationCellLaws.count_cell_inv cc_b2 /\
      MutationCellLaws.cc_committed cc_b1 = (old + n2)%N /\
      MutationCellLaws.cc_committed cc_b2 = ((old + n2) + n1)%N /\
      MutationCellLaws.cc_committed cc_a2 = (old + n1 + n2)%N /\
      MutationCellLaws.cc_committed cc_a2 = MutationCellLaws.cc_committed cc_b2 /\
      MutationCellLaws.cc_retire_generation cc_a2 = Some cc_ret /\
      MutationCellLaws.count_cell_inv cc_ret /\
      MutationCellLaws.cc_gen cc_ret = S cgen /\
      MutationCellLaws.cc_committed cc_ret = 0%N /\
      MutationCellLaws.handle_valid cc_ret h1 = false.
Proof.
  intros cid cgen old n1 n2 req1 req2 idx1 idx2 Hneq Hle cc0 h1 h2.
  assert (Hinv0 : MutationCellLaws.count_cell_inv cc0).
  { unfold MutationCellLaws.count_cell_inv, cc0; cbn.
    split; [lia |].
    split; [constructor | intros t Ht; contradiction]. }
  assert (Hle1 : N.leb (old + 0 + n1)%N MutationCellLaws.U64_MAX = true)
    by (apply N.leb_le; lia).
  assert (Hle2 : N.leb (old + (n1 + 0) + n2)%N MutationCellLaws.U64_MAX = true)
    by (apply N.leb_le; lia).
  assert (Hneq12 : Nat.eqb req2 req1 = false) by (apply Nat.eqb_neq; auto).
  assert (Hneq21 : Nat.eqb req1 req2 = false) by (apply Nat.eqb_neq; auto).
  assert (Hgen_ne : Nat.eqb cgen (S cgen) = false) by (apply Nat.eqb_neq; lia).
  eexists (MutationCellLaws.mkCountCellState cid cgen old [MutationCellLaws.mkAddOnce cid cgen req1 n1] true).
  eexists (MutationCellLaws.mkCountCellState cid cgen old
    [MutationCellLaws.mkAddOnce cid cgen req2 n2; MutationCellLaws.mkAddOnce cid cgen req1 n1] true).
  eexists (MutationCellLaws.mkCountCellState cid cgen (old + n1)%N
    [MutationCellLaws.mkAddOnce cid cgen req2 n2] true).
  eexists (MutationCellLaws.mkCountCellState cid cgen ((old + n1) + n2)%N [] true).
  eexists (MutationCellLaws.mkCountCellState cid cgen (old + n2)%N
    [MutationCellLaws.mkAddOnce cid cgen req1 n1] true).
  eexists (MutationCellLaws.mkCountCellState cid cgen ((old + n2) + n1)%N [] true).
  eexists (MutationCellLaws.mkCountCellState cid (S cgen) 0%N [] true).
  unfold MutationCellLaws.cc_issue_allowance, MutationCellLaws.cc_commit_add,
    MutationCellLaws.cc_retire_generation, MutationCellLaws.handle_valid, cc0, h1, h2; cbn.
  rewrite Hle1, Hneq12, Hle2, Hneq21, !Nat.eqb_refl, Hgen_ne.
  cbn.
  assert (Hinv_i1 : MutationCellLaws.count_cell_inv
    (MutationCellLaws.mkCountCellState cid cgen old [MutationCellLaws.mkAddOnce cid cgen req1 n1] true)).
  { unfold MutationCellLaws.count_cell_inv; cbn.
    split; [lia |].
    split; [repeat constructor; intro Hin; inversion Hin |].
    intros t [Ht | Ht]; [subst; cbn; split; reflexivity | contradiction]. }
  assert (Hinv_i2 : MutationCellLaws.count_cell_inv
    (MutationCellLaws.mkCountCellState cid cgen old
      [MutationCellLaws.mkAddOnce cid cgen req2 n2; MutationCellLaws.mkAddOnce cid cgen req1 n1] true)).
  { unfold MutationCellLaws.count_cell_inv; cbn.
    split; [lia |].
    split; [constructor; [intros [Heq | Hfalse]; [apply Hneq; exact Heq | exact Hfalse] |
                         constructor; [intro Hin; inversion Hin | constructor]] |].
    intros t [Ht | [Ht | Ht]]; subst; cbn; try (split; reflexivity); contradiction. }
  assert (Hinv_a1 : MutationCellLaws.count_cell_inv
    (MutationCellLaws.mkCountCellState cid cgen (old + n1)%N [MutationCellLaws.mkAddOnce cid cgen req2 n2] true)).
  { unfold MutationCellLaws.count_cell_inv; cbn.
    split; [lia |].
    split; [constructor; [intro Hin; inversion Hin | constructor] |].
    intros t [Ht | Ht]; subst; cbn; [split; reflexivity | contradiction]. }
  assert (Hinv_a2 : MutationCellLaws.count_cell_inv
    (MutationCellLaws.mkCountCellState cid cgen ((old + n1) + n2)%N [] true)).
  { unfold MutationCellLaws.count_cell_inv; cbn.
    split; [lia |].
    split; [constructor | intros t Ht; contradiction]. }
  assert (Hinv_b1 : MutationCellLaws.count_cell_inv
    (MutationCellLaws.mkCountCellState cid cgen (old + n2)%N [MutationCellLaws.mkAddOnce cid cgen req1 n1] true)).
  { unfold MutationCellLaws.count_cell_inv; cbn.
    split; [lia |].
    split; [constructor; [intro Hin; inversion Hin | constructor] |].
    intros t [Ht | Ht]; subst; cbn; [split; reflexivity | contradiction]. }
  assert (Hinv_b2 : MutationCellLaws.count_cell_inv
    (MutationCellLaws.mkCountCellState cid cgen ((old + n2) + n1)%N [] true)).
  { unfold MutationCellLaws.count_cell_inv; cbn.
    split; [lia |].
    split; [constructor | intros t Ht; contradiction]. }
  assert (Hinv_ret : MutationCellLaws.count_cell_inv
    (MutationCellLaws.mkCountCellState cid (S cgen) 0%N [] true)).
  { unfold MutationCellLaws.count_cell_inv, MutationCellLaws.U64_MAX; cbn.
    split; [lia |].
    split; [constructor | intros t Ht; contradiction]. }
  repeat (split; [try assumption; try reflexivity; try lia |]);
    try assumption; try reflexivity; try lia.
Qed.

Lemma find_update_child_same : forall cid fn xs ch,
  mc_child_id (fn ch) = mc_child_id ch ->
  find_child cid xs = Some ch ->
  find_child cid (update_child cid fn xs) = Some (fn ch).
Proof.
  intros cid fn xs ch Hcid Hfind.
  induction xs as [| x rest IH]; cbn in *; [discriminate |].
  destruct (Nat.eqb (mc_child_id x) cid) eqn:Heq.
  - inversion Hfind; subst. cbn. rewrite Hcid, Heq. reflexivity.
  - cbn. rewrite Heq. exact (IH Hfind).
Qed.

Theorem mut_client_double_add_refused :
  forall cc h req cc' st cid st',
    (MutationCellLaws.count_cell_inv cc ->
     MutationCellLaws.cc_commit_add cc h req = Some cc' ->
     MutationCellLaws.cc_commit_add cc' h req = None) /\
    (mc_commit_child st cid h = Some st' ->
     mc_commit_child st' cid h = None).
Proof.
  intros cc h req cc' st cid st'.
  split.
  - intros Hinv Hcom.
    destruct (proj1 (proj2 (MutationCellLaws.mut_count_cell_conserves_bound cc Hinv)) h req cc' Hcom)
      as [_ [_ Hnone]].
    exact Hnone.
  - intro Hmc.
    unfold mc_commit_child in *.
    destruct (find_child cid (mcs_children st)) as [ch |] eqn:Hfind; [| discriminate].
    destruct (mc_phase ch); try discriminate.
    destruct (mc_cancelled ch); [discriminate |].
    destruct (mc_has_token ch); [| discriminate].
    destruct (MutationCellLaws.cc_commit_add (mcs_cell st) h (mc_req_id ch)) as [cc1 |] eqn:Hadd;
      [| discriminate].
    inversion Hmc; subst; clear Hmc.
    cbn.
    rewrite (find_update_child_same cid
      (fun _ => mkClientChild (mc_child_id ch) (mc_req_id ch) (mc_amount ch)
        HandlerAsyncLaws.PhaseCommitted false (mc_joined ch) false)
      (mcs_children st) ch eq_refl Hfind).
    cbn. reflexivity.
Qed.

Lemma all_joined_false_if_unjoined : forall ch xs,
  In ch xs ->
  mc_joined ch = false ->
  mc_all_joined xs = false.
Proof.
  intros ch xs Hin Hnot.
  destruct (mc_all_joined xs) eqn:Hall; [| reflexivity].
  unfold mc_all_joined in Hall.
  rewrite forallb_forall in Hall.
  specialize (Hall ch Hin).
  rewrite Hnot in Hall. discriminate.
Qed.

Theorem mut_client_pre_join_reuse_refused :
  forall st ch,
    In ch (mcs_children st) ->
    mc_joined ch = false ->
    mc_reuse_parent st = None /\
    mc_quiescent_retire st = None.
Proof.
  intros st ch Hin Hnot.
  pose proof (all_joined_false_if_unjoined ch (mcs_children st) Hin Hnot) as Hfalse.
  unfold mc_reuse_parent, mc_quiescent_retire.
  rewrite Hfalse.
  split; reflexivity.
Qed.

Theorem mut_client_allowance_at_u64_limit :
  let old := (MutationCellLaws.U64_MAX - 5)%N in
  let initial := MutationCellLaws.mkCountCellState 1 1 old [] true in
  let handle := MutationCellLaws.mkCountHandle 1 1 0 in
  let first := MutationCellLaws.mkAddOnce 1 1 11 3 in
  let cancelled := MutationCellLaws.mkAddOnce 1 1 12 2 in
  let replacement := MutationCellLaws.mkAddOnce 1 1 13 2 in
  let reserved := MutationCellLaws.mkCountCellState 1 1 old [first] true in
  let full := MutationCellLaws.mkCountCellState 1 1 old [cancelled; first] true in
  let reissued := MutationCellLaws.mkCountCellState 1 1 old [replacement; first] true in
  let intermediate := MutationCellLaws.mkCountCellState 1 1 (old + 3)%N [replacement] true in
  let committed := MutationCellLaws.mkCountCellState 1 1 MutationCellLaws.U64_MAX [] true in
  MutationCellLaws.cc_issue_allowance initial 11 3 = Some reserved /\
  MutationCellLaws.cc_issue_allowance reserved 12 2 = Some full /\
  MutationCellLaws.cc_issue_allowance full 13 1 = None /\
  MutationCellLaws.cc_cancel_precommit full 12 = Some reserved /\
  MutationCellLaws.cc_issue_allowance reserved 13 3 = None /\
  MutationCellLaws.cc_issue_allowance reserved 13 2 = Some reissued /\
  MutationCellLaws.cc_commit_add reissued handle 11 = Some intermediate /\
  MutationCellLaws.cc_commit_add intermediate handle 13 = Some committed /\
  MutationCellLaws.cc_issue_allowance committed 14 1 = None.
Proof. repeat split; reflexivity. Qed.

Definition mut_generation_max : N := 4294967295.

Definition mut_generation_successor (generation : N) : option N :=
  if (generation <? mut_generation_max)%N then Some (N.succ generation) else None.

Theorem mut_generation_successor_increases_without_wrap :
  forall generation next,
    mut_generation_successor generation = Some next ->
    (generation < next <= mut_generation_max)%N.
Proof.
  intros generation next Hnext.
  unfold mut_generation_successor in Hnext.
  destruct (generation <? mut_generation_max)%N eqn:Hroom; [| discriminate].
  apply N.ltb_lt in Hroom.
  inversion Hnext; subst next.
  lia.
Qed.

Theorem mut_generation_exhaustion_refused :
  forall generation,
    (mut_generation_max <= generation)%N ->
    mut_generation_successor generation = None.
Proof.
  intros generation Hfull.
  unfold mut_generation_successor.
  apply N.ltb_ge in Hfull.
  now rewrite Hfull.
Qed.

Theorem mut_client_cross_cell_handle_refused :
  forall cc h req,
    MutationCellLaws.ch_cell h <> MutationCellLaws.cc_id cc ->
    MutationCellLaws.handle_valid cc h = false /\
    MutationCellLaws.cc_commit_add cc h req = None.
Proof.
  intros cc h req Hneq.
  unfold MutationCellLaws.cc_commit_add, MutationCellLaws.handle_valid.
  apply Nat.eqb_neq in Hneq.
  rewrite Hneq, Bool.andb_false_r.
  cbn.
  split; reflexivity.
Qed.

Theorem mut_client_duplicate_req_id_refused :
  forall cc req amt,
    In req (map MutationCellLaws.ao_req (MutationCellLaws.cc_tokens cc)) ->
    MutationCellLaws.cc_issue_allowance cc req amt = None.
Proof.
  intros cc req amt Hin.
  unfold MutationCellLaws.cc_issue_allowance.
  apply MutationCellLaws.has_req_In in Hin.
  rewrite Hin, Bool.orb_true_r.
  reflexivity.
Qed.

Theorem mut_client_precommit_join_and_postcancel_commit_refused :
  forall st cid ch st' h,
    find_child cid (mcs_children st) = Some ch ->
    mc_phase ch = HandlerAsyncLaws.PhasePreCommit ->
    mc_join_child st cid = None /\
    (mc_cancel_child st cid = (HandlerAsyncLaws.CtrlCancelCancelled, st') ->
     mc_commit_child st' cid h = None /\
     mc_cancel_child st' cid = (HandlerAsyncLaws.CtrlNotLive, st')).
Proof.
  intros st cid ch st' h Hfind Hphase.
  split.
  - unfold mc_join_child. rewrite Hfind, Hphase. reflexivity.
  - intro Hcan.
    unfold mc_cancel_child in Hcan.
    rewrite Hfind, Hphase in Hcan.
    destruct (MutationCellLaws.cc_cancel_precommit (mcs_cell st) (mc_req_id ch)) as [cc' |] eqn:Hcc;
      [| discriminate].
    inversion Hcan; subst; clear Hcan.
    unfold mc_commit_child, mc_cancel_child. cbn.
    rewrite (find_update_child_same cid
      (fun _ => mkClientChild (mc_child_id ch) (mc_req_id ch) (mc_amount ch)
        HandlerAsyncLaws.PhaseTerminal true (mc_joined ch) false)
      (mcs_children st) ch eq_refl Hfind).
    cbn. split; reflexivity.
Qed.

(* ================================================================= *)
(* Part 3: Q25bl Cell Protocols and Snapshot Invalidation            *)
(* ================================================================= *)

Record CellFrontendState : Type := mkCellFrontendState {
  cfs_cell : MutationCellLaws.LocalCell;
  cfs_clauses : list MutationCellLaws.Clause;
  cfs_pkt : MutationCellLaws.CurrentPacket;
  cfs_open_debt : option MutationCellLaws.CloseDebt;
  cfs_guards : list nat;
}.

Definition snapshot_currently_valid
  (st : CellFrontendState)
  (s : MutationCellLaws.Snapshot)
  : Prop :=
  MutationCellLaws.snap_cell s = MutationCellLaws.cur_cell (cfs_pkt st) /\
  MutationCellLaws.snap_event s = MutationCellLaws.cur_event (cfs_pkt st) /\
  MutationCellLaws.snap_payload s = MutationCellLaws.cur_payload (cfs_pkt st).

Definition cf_take_snapshot (st : CellFrontendState) : option MutationCellLaws.Snapshot :=
  match cfs_open_debt st, MutationCellLaws.lc_mask (cfs_cell st) with
  | None, MutationCellLaws.MaskClosed =>
      Some (MutationCellLaws.mkSnapshot
        (MutationCellLaws.cur_cell (cfs_pkt st))
        (MutationCellLaws.cur_event (cfs_pkt st))
        (MutationCellLaws.cur_payload (cfs_pkt st)))
  | _, _ => None
  end.

Definition cf_read_snapshot_as_current
  (st : CellFrontendState)
  (s : MutationCellLaws.Snapshot)
  (i : nat)
  : option nat :=
  if Nat.eqb (MutationCellLaws.snap_cell s) (MutationCellLaws.cur_cell (cfs_pkt st)) &&
     Nat.eqb (MutationCellLaws.snap_event s) (MutationCellLaws.cur_event (cfs_pkt st))
  then nth_error (MutationCellLaws.cur_payload (cfs_pkt st)) i
  else None.

Definition cf_write_cell
  (st : CellFrontendState)
  (r' : MutationCellLaws.CellRecord)
  (new_payload : list nat)
  : option CellFrontendState :=
  match cfs_open_debt st, MutationCellLaws.lc_mask (cfs_cell st), MutationCellLaws.lc_content (cfs_cell st) with
  | None, MutationCellLaws.MaskClosed, MutationCellLaws.CellFull _ =>
      if MutationCellLaws.all_clauses_hold_b (cfs_clauses st) r' then
        Some (mkCellFrontendState
          (MutationCellLaws.mkLocalCell
            (MutationCellLaws.lc_id (cfs_cell st))
            (MutationCellLaws.lc_supports_empty (cfs_cell st))
            MutationCellLaws.MaskClosed
            (MutationCellLaws.CellFull r'))
          (cfs_clauses st)
          (MutationCellLaws.mkCurrentPacket
            (MutationCellLaws.cur_cell (cfs_pkt st))
            (S (MutationCellLaws.cur_event (cfs_pkt st)))
            new_payload)
          None
          (cfs_guards st))
      else None
  | _, _, _ => None
  end.

Definition cf_reentrant_access
  (st : CellFrontendState)
  (target_cid : nat)
  : option MutationCellLaws.CellRecord :=
  if Nat.eqb target_cid (MutationCellLaws.lc_id (cfs_cell st)) then
    match MutationCellLaws.lc_mask (cfs_cell st), cfs_open_debt st, MutationCellLaws.lc_content (cfs_cell st) with
    | MutationCellLaws.MaskClosed, None, MutationCellLaws.CellFull r => Some r
    | _, _, _ => None
    end
  else None.

Fixpoint val_has_guard_or_debt (v : MutationCellLaws.ResourceVal) : bool :=
  let fix any_gd (xs : list MutationCellLaws.ResourceVal) : bool :=
    match xs with
    | [] => false
    | y :: ys => val_has_guard_or_debt y || any_gd ys
    end in
  match v with
  | MutationCellLaws.ROpenDebt _ _ => true
  | MutationCellLaws.RGuard _ _ _ => true
  | MutationCellLaws.RLocalCell _ c => val_has_guard_or_debt c
  | MutationCellLaws.RBorrowCell _ c => val_has_guard_or_debt c
  | MutationCellLaws.RContinuation c => val_has_guard_or_debt c
  | MutationCellLaws.RFrame xs => any_gd xs
  | MutationCellLaws.RClosure xs => any_gd xs
  | _ => false
  end.

Lemma val_guard_or_debt_blocks_suspend : forall v,
  val_has_guard_or_debt v = true ->
  MutationCellLaws.val_suspend v = false.
Proof.
  induction v using MutationCellLaws.ResourceVal_ind_deep; cbn; intros Hgd;
    try discriminate; try reflexivity; auto.
  - induction xs as [| x ys IHxs]; cbn in *; [discriminate |].
    inversion H; subst.
    destruct (val_has_guard_or_debt x) eqn:Hx.
    + rewrite (H2 eq_refl). reflexivity.
    + cbn in Hgd. rewrite IHxs; [apply andb_false_r | exact H3 | exact Hgd].
  - induction xs as [| x ys IHxs]; cbn in *; [discriminate |].
    inversion H; subst.
    destruct (val_has_guard_or_debt x) eqn:Hx.
    + rewrite (H2 eq_refl). reflexivity.
    + cbn in Hgd. rewrite IHxs; [apply andb_false_r | exact H3 | exact Hgd].
Qed.

Definition cf_return_value
  (st : CellFrontendState)
  (v : MutationCellLaws.ResourceVal)
  : option MutationCellLaws.ResourceVal :=
  match cfs_open_debt st with
  | Some _ => None
  | None =>
      if MutationCellLaws.val_suspend v && MutationCellLaws.is_empty_list (cfs_guards st)
      then Some v
      else None
  end.

Theorem snapshot_valid_before_write :
  forall st s i v,
    cf_take_snapshot st = Some s ->
    nth_error (MutationCellLaws.cur_payload (cfs_pkt st)) i = Some v ->
    snapshot_currently_valid st s /\
    cf_read_snapshot_as_current st s i = Some v.
Proof.
  intros st s i v Hsnap Hnth.
  unfold cf_take_snapshot in Hsnap.
  destruct (cfs_open_debt st); [discriminate |].
  destruct (MutationCellLaws.lc_mask (cfs_cell st)); [| discriminate].
  inversion Hsnap; subst; clear Hsnap.
  unfold snapshot_currently_valid, cf_read_snapshot_as_current; cbn.
  rewrite !Nat.eqb_refl. cbn.
  split; [repeat split; reflexivity | exact Hnth].
Qed.

Theorem snapshot_invalidated_by_write :
  forall st s r' new_payload st' i,
    cf_take_snapshot st = Some s ->
    cf_write_cell st r' new_payload = Some st' ->
    ~ snapshot_currently_valid st' s /\
    cf_read_snapshot_as_current st' s i = None.
Proof.
  intros st s r' new_payload st' i Hsnap Hwrite.
  unfold cf_take_snapshot in Hsnap.
  unfold cf_write_cell in Hwrite.
  destruct (cfs_open_debt st); [discriminate |].
  destruct (MutationCellLaws.lc_mask (cfs_cell st)); [| discriminate].
  destruct (MutationCellLaws.lc_content (cfs_cell st)); [discriminate |].
  destruct (MutationCellLaws.all_clauses_hold_b (cfs_clauses st) r'); [| discriminate].
  inversion Hsnap; subst; clear Hsnap.
  inversion Hwrite; subst; clear Hwrite.
  unfold snapshot_currently_valid, cf_read_snapshot_as_current; cbn.
  assert (Hne : Nat.eqb (MutationCellLaws.cur_event (cfs_pkt st))
                        (S (MutationCellLaws.cur_event (cfs_pkt st))) = false)
    by (apply Nat.eqb_neq; lia).
  rewrite Hne, andb_false_r.
  split; [intros [_ [Hev _]]; lia | reflexivity].
Qed.

Theorem reentrant_open_invariant_refused :
  forall st scope lifted debt scope2 lifted2,
    (MutationCellLaws.lc_mask (cfs_cell st) = MutationCellLaws.MaskOpen scope lifted \/
     cfs_open_debt st = Some debt) ->
    cf_reentrant_access st (MutationCellLaws.lc_id (cfs_cell st)) = None /\
    (MutationCellLaws.lc_mask (cfs_cell st) = MutationCellLaws.MaskOpen scope lifted ->
     MutationCellLaws.cell_open (cfs_cell st) scope2 lifted2 = None).
Proof.
  intros st scope lifted debt scope2 lifted2 Hopen.
  split.
  - unfold cf_reentrant_access.
    rewrite Nat.eqb_refl.
    destruct Hopen as [Hmask | Hdebt].
    + rewrite Hmask. reflexivity.
    + rewrite Hdebt. destruct (MutationCellLaws.lc_mask (cfs_cell st)); reflexivity.
  - intro Hmask.
    exact (MutationCellLaws.mut_cell_reopen_refused (cfs_cell st) scope lifted scope2 lifted2 Hmask).
Qed.

Theorem escaped_guard_refused :
  forall st v,
    (val_has_guard_or_debt v = true \/
     cfs_guards st <> [] \/
     cfs_open_debt st <> None) ->
    cf_return_value st v = None.
Proof.
  intros st v Hcond.
  unfold cf_return_value.
  destruct (cfs_open_debt st) eqn:Hdebt; [reflexivity |].
  destruct Hcond as [Hgd | [Hgs | Hnone]].
  - rewrite (val_guard_or_debt_blocks_suspend v Hgd). reflexivity.
  - destruct (cfs_guards st); [contradiction |].
    cbn. rewrite andb_false_r. reflexivity.
  - contradiction.
Qed.

End ExtensionClients.
