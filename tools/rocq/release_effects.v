(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
Import ListNotations.

(* Closed release effect lattice, helper composition, opaque client
   preservation, write-and-restore refusal, mandatory export bounds, and
   alias-invariant call identities for Q25em.
   Contract owners: [Package effect contracts](../../docs/language/first-release.md#package-effect-contracts)
   and [package effect evidence](../../docs/assurance/completion-log.md#q25em-qualify-closed-effect-inference-within-release-packages). *)
Module ReleaseEffects.

(* ================================================================= *)
(* Part 1: Canonical Call Identities and Alias Invariance            *)
(* ================================================================= *)

Record CallIdentity : Type := mkCallId {
  ci_pkg_instance : nat;
  ci_module_id : nat;
  ci_decl_id : nat;
  ci_source_name : nat;
}.

Definition call_id_eqb (a b : CallIdentity) : bool :=
  (ci_pkg_instance a =? ci_pkg_instance b) &&
  (ci_module_id a =? ci_module_id b) &&
  (ci_decl_id a =? ci_decl_id b) &&
  (ci_source_name a =? ci_source_name b).

Lemma call_id_eqb_eq : forall a b,
  call_id_eqb a b = true <-> a = b.
Proof.
  intros [p1 m1 d1 n1] [p2 m2 d2 n2].
  unfold call_id_eqb; simpl.
  rewrite !andb_true_iff, !Nat.eqb_eq.
  split.
  - intros [[[Hp Hm] Hd] Hn]. subst. reflexivity.
  - intro H. inversion H. repeat split; reflexivity.
Qed.

Definition resolve_aliased_call
  (pkg_inst mod_id decl_id src_name _alias_name : nat) : CallIdentity :=
  mkCallId pkg_inst mod_id decl_id src_name.

Theorem aliased_call_identity_distinct :
  forall pkg1 pkg2 mod1 mod2 decl1 decl2 name alias1 alias2,
    mod1 <> mod2 ->
    let c1 := resolve_aliased_call pkg1 mod1 decl1 name alias1 in
    let c2 := resolve_aliased_call pkg2 mod2 decl2 name alias2 in
    c1 <> c2 /\ call_id_eqb c1 c2 = false.
Proof.
  intros pkg1 pkg2 mod1 mod2 decl1 decl2 name alias1 alias2 Hmod.
  cbv zeta.
  split.
  - intro Heq.
    inversion Heq.
    contradiction.
  - destruct (call_id_eqb (resolve_aliased_call pkg1 mod1 decl1 name alias1)
                          (resolve_aliased_call pkg2 mod2 decl2 name alias2)) eqn:E.
    + apply call_id_eqb_eq in E.
      inversion E.
      contradiction.
    + reflexivity.
Qed.

(* ================================================================= *)
(* Part 2: Closed Effect Footprint Lattice                           *)
(* ================================================================= *)

Record Footprint : Type := mkFootprint {
  fp_reads : list nat;
  fp_writes : list nat;
  fp_calls : list CallIdentity;
}.

Definition fp_empty : Footprint := mkFootprint [] [] [].

Definition fp_compose (a b : Footprint) : Footprint :=
  mkFootprint
    (fp_reads a ++ fp_reads b)
    (fp_writes a ++ fp_writes b)
    (fp_calls a ++ fp_calls b).

Fixpoint fp_compose_list (fps : list Footprint) : Footprint :=
  match fps with
  | [] => fp_empty
  | f :: rest => fp_compose f (fp_compose_list rest)
  end.

Definition fp_subset (a b : Footprint) : Prop :=
  (forall p, In p (fp_reads a) -> In p (fp_reads b ++ fp_writes b)) /\
  (forall p, In p (fp_writes a) -> In p (fp_writes b)) /\
  (forall c, In c (fp_calls a) -> In c (fp_calls b)).

Lemma fp_subset_refl : forall a, fp_subset a a.
Proof.
  intro a.
  unfold fp_subset.
  repeat split; intros x Hx.
  - apply in_or_app. left. exact Hx.
  - exact Hx.
  - exact Hx.
Qed.

Theorem footprint_subset_trans : forall a b c,
  fp_subset a b ->
  fp_subset b c ->
  fp_subset a c.
Proof.
  intros a b c [Har [Haw Hac]] [Hbr [Hbw Hbc]].
  unfold fp_subset.
  repeat split.
  - intros p Hp.
    apply Har in Hp.
    apply in_app_or in Hp.
    destruct Hp as [Hrb | Hwb].
    + apply Hbr. exact Hrb.
    + apply in_or_app. right. apply Hbw. exact Hwb.
  - intros p Hp. apply Hbw, Haw. exact Hp.
  - intros f Hf. apply Hbc, Hac. exact Hf.
Qed.

Theorem footprint_compose_sound : forall a b bound,
  fp_subset a bound ->
  fp_subset b bound ->
  fp_subset (fp_compose a b) bound.
Proof.
  intros a b bound [Har [Haw Hac]] [Hbr [Hbw Hbc]].
  unfold fp_subset, fp_compose; simpl.
  repeat split.
  - intros p Hp.
    apply in_app_or in Hp.
    destruct Hp as [Hpa | Hpb]; [apply Har | apply Hbr]; assumption.
  - intros p Hp.
    apply in_app_or in Hp.
    destruct Hp as [Hpa | Hpb]; [apply Haw | apply Hbw]; assumption.
  - intros f Hf.
    apply in_app_or in Hf.
    destruct Hf as [Hfa | Hfb]; [apply Hac | apply Hbc]; assumption.
Qed.

Lemma fp_compose_mono : forall a1 a2 b1 b2,
  fp_subset a1 b1 ->
  fp_subset a2 b2 ->
  fp_subset (fp_compose a1 a2) (fp_compose b1 b2).
Proof.
  intros a1 a2 b1 b2 [Ha1r [Ha1w Ha1c]] [Ha2r [Ha2w Ha2c]].
  unfold fp_subset, fp_compose; simpl.
  repeat split.
  - intros p Hp.
    apply in_app_or in Hp.
    destruct Hp as [Hp1 | Hp2].
    + apply Ha1r in Hp1.
      apply in_app_or in Hp1.
      destruct Hp1 as [Hr1 | Hw1].
      * apply in_or_app. left. apply in_or_app. left. exact Hr1.
      * apply in_or_app. right. apply in_or_app. left. exact Hw1.
    + apply Ha2r in Hp2.
      apply in_app_or in Hp2.
      destruct Hp2 as [Hr2 | Hw2].
      * apply in_or_app. left. apply in_or_app. right. exact Hr2.
      * apply in_or_app. right. apply in_or_app. right. exact Hw2.
  - intros p Hp.
    apply in_app_or in Hp.
    apply in_or_app.
    destruct Hp as [Hp1 | Hp2]; [left; apply Ha1w | right; apply Ha2w]; assumption.
  - intros f Hf.
    apply in_app_or in Hf.
    apply in_or_app.
    destruct Hf as [Hf1 | Hf2]; [left; apply Ha1c | right; apply Ha2c]; assumption.
Qed.

Lemma fp_compose_list_mono : forall xs ys,
  Forall2 fp_subset xs ys ->
  fp_subset (fp_compose_list xs) (fp_compose_list ys).
Proof.
  intros xs ys H.
  induction H as [| x y xs' ys' Hxy Hrest IH]; simpl.
  - apply fp_subset_refl.
  - apply fp_compose_mono; assumption.
Qed.

(* ================================================================= *)
(* Part 3: Visibility, Release Effect Bounds, and Helper Composition *)
(* ================================================================= *)

Inductive Visibility : Type :=
| VisPublic
| VisInternal
| VisPrivate.

Inductive EffectBound : Type :=
| BoundExplicit (fp : Footprint)
| BoundInferred (fp : Footprint)
| BoundMissing.

Record DeclSig : Type := mkDeclSig {
  ds_id : CallIdentity;
  ds_vis : Visibility;
  ds_bound : EffectBound;
  ds_body_fp : Footprint;
  ds_closed : bool;
}.

Definition decl_effective_fp (d : DeclSig) : option Footprint :=
  match ds_bound d with
  | BoundExplicit fp => Some fp
  | BoundInferred fp =>
      match ds_vis d with
      | VisPublic => None
      | VisInternal | VisPrivate => if ds_closed d then Some fp else None
      end
  | BoundMissing => None
  end.

Definition decl_body_checked (d : DeclSig) : Prop :=
  match decl_effective_fp d with
  | Some bound => fp_subset (ds_body_fp d) bound
  | None => False
  end.

Definition helper_effective_or_empty (d : DeclSig) : Footprint :=
  match decl_effective_fp d with
  | Some fp => fp
  | None => fp_empty
  end.

Lemma helpers_body_subset_effective : forall helpers,
  Forall (fun h => ds_vis h <> VisPublic /\ decl_body_checked h) helpers ->
  Forall2 fp_subset (map ds_body_fp helpers) (map helper_effective_or_empty helpers).
Proof.
  intros helpers H.
  induction H as [| h rest [Hvis Hchk] Hrest IH]; simpl.
  - constructor.
  - constructor.
    + unfold decl_body_checked in Hchk.
      unfold helper_effective_or_empty.
      destruct (decl_effective_fp h) as [eff|]; [exact Hchk | contradiction].
    + exact IH.
Qed.

Theorem export_bound_discharged_by_helpers :
  forall (helpers : list DeclSig) (local_fp export_bound : Footprint),
    Forall (fun h => ds_vis h <> VisPublic /\ decl_body_checked h) helpers ->
    fp_subset
      (fp_compose local_fp (fp_compose_list (map helper_effective_or_empty helpers)))
      export_bound ->
    fp_subset
      (fp_compose local_fp (fp_compose_list (map ds_body_fp helpers)))
      export_bound.
Proof.
  intros helpers local_fp export_bound Hhelpers Hbound.
  eapply footprint_subset_trans; [| exact Hbound].
  apply fp_compose_mono.
  - apply fp_subset_refl.
  - apply fp_compose_list_mono.
    apply helpers_body_subset_effective.
    exact Hhelpers.
Qed.

(* ================================================================= *)
(* Part 4: Opaque Client Preservation and Evolution Refusals         *)
(* ================================================================= *)

Definition client_effect_checked
  (client_local provider_export_bound client_bound : Footprint) : Prop :=
  fp_subset (fp_compose client_local provider_export_bound) client_bound.

Theorem opaque_client_preserved_under_helper_refactor :
  forall (fp_before fp_after : Footprint)
         (provider_after : DeclSig)
         (helpers_after : list DeclSig)
         (local_after client_local client_bound : Footprint),
    ds_vis provider_after = VisPublic ->
    ds_bound provider_after = BoundExplicit fp_after ->
    ds_body_fp provider_after =
      fp_compose local_after (fp_compose_list (map ds_body_fp helpers_after)) ->
    Forall (fun h => ds_vis h <> VisPublic /\ decl_body_checked h) helpers_after ->
    fp_subset
      (fp_compose local_after (fp_compose_list (map helper_effective_or_empty helpers_after)))
      fp_after ->
    fp_subset fp_after fp_before ->
    client_effect_checked client_local fp_before client_bound ->
    decl_body_checked provider_after /\ client_effect_checked client_local fp_after client_bound.
Proof.
  intros fp_before fp_after provider_after helpers_after local_after client_local client_bound
    Hvis Hbound Hbody Hhelpers Hhelpers_ok Hsub Hclient.
  split.
  - unfold decl_body_checked, decl_effective_fp.
    rewrite Hbound, Hbody.
    apply export_bound_discharged_by_helpers; assumption.
  - unfold client_effect_checked in *.
    eapply footprint_subset_trans; [| exact Hclient].
    apply fp_compose_mono; [apply fp_subset_refl | exact Hsub].
Qed.

Definition exec_write_and_restore (param : nat) : Footprint :=
  mkFootprint [param] [param] [].

Definition reads_only_bound (param : nat) : Footprint :=
  mkFootprint [param] [] [].

Theorem write_and_restore_violates_reads_only :
  forall (param : nat) (extra_reads : list nat) (extra_calls : list CallIdentity),
    ~ fp_subset (exec_write_and_restore param)
        (mkFootprint (param :: extra_reads) [] extra_calls).
Proof.
  intros param extra_reads extra_calls [_ [Hwrites _]].
  assert (Hin : In param (fp_writes (exec_write_and_restore param))).
  { simpl. left. reflexivity. }
  apply Hwrites in Hin.
  simpl in Hin.
  exact Hin.
Qed.

Lemma write_and_restore_violates_reads_only_direct : forall param,
  ~ fp_subset (exec_write_and_restore param) (reads_only_bound param).
Proof.
  intro param.
  apply (write_and_restore_violates_reads_only param [] []).
Qed.

Theorem widened_bound_refuses_unchanged_client :
  forall (fp_before fp_widened client_local client_bound : Footprint) (new_write : nat),
    client_effect_checked client_local fp_before client_bound ->
    In new_write (fp_writes fp_widened) ->
    ~ In new_write (fp_writes client_bound) ->
    ~ client_effect_checked client_local fp_widened client_bound.
Proof.
  intros fp_before fp_widened client_local client_bound new_write _ Hwin Hnot [_ [Hwrites _]].
  apply Hnot.
  apply Hwrites.
  unfold fp_compose; simpl.
  apply in_or_app. right. exact Hwin.
Qed.

Lemma widened_call_bound_refuses_unchanged_client :
  forall (fp_widened client_local client_bound : Footprint) (new_call : CallIdentity),
    In new_call (fp_calls fp_widened) ->
    ~ In new_call (fp_calls client_bound) ->
    ~ client_effect_checked client_local fp_widened client_bound.
Proof.
  intros fp_widened client_local client_bound new_call Hcin Hnot [_ [_ Hcalls]].
  apply Hnot.
  apply Hcalls.
  unfold fp_compose; simpl.
  apply in_or_app. right. exact Hcin.
Qed.

(* ================================================================= *)
(* Part 5: Mandatory Release Policy Covers All Public Exports        *)
(* ================================================================= *)

Definition release_policy_checked (require_explicit : bool) (decls : list DeclSig) : Prop :=
  Forall (fun d =>
    match ds_vis d with
    | VisPublic =>
        if require_explicit
        then exists fp, ds_bound d = BoundExplicit fp /\ decl_body_checked d
        else decl_body_checked d \/ ds_bound d = BoundMissing
    | VisInternal | VisPrivate => decl_body_checked d
    end) decls.

Theorem release_policy_covers_all_exports :
  forall (decls : list DeclSig) (d : DeclSig),
    release_policy_checked true decls ->
    In d decls ->
    ds_vis d = VisPublic ->
    exists fp, ds_bound d = BoundExplicit fp /\ fp_subset (ds_body_fp d) fp.
Proof.
  intros decls d Hpol Hin Hvis.
  unfold release_policy_checked in Hpol.
  rewrite Forall_forall in Hpol.
  specialize (Hpol d Hin).
  rewrite Hvis in Hpol.
  destruct Hpol as [fp [Hbound Hchk]].
  exists fp.
  split; [exact Hbound |].
  unfold decl_body_checked, decl_effective_fp in Hchk.
  rewrite Hbound in Hchk.
  exact Hchk.
Qed.

End ReleaseEffects.
