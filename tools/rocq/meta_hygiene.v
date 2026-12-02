(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
Import ListNotations.

Module MetaHygiene.

(* ================================================================= *)
(* Part 1: Nominal Descriptor Privacy & Coherence                    *)
(* ================================================================= *)

Record TypeId : Type := mkTypeId {
  tid_module : nat;
  tid_name : nat;
}.

Definition type_id_eqb (a b : TypeId) : bool :=
  Nat.eqb (tid_module a) (tid_module b) && Nat.eqb (tid_name a) (tid_name b).

Lemma type_id_eqb_refl : forall a, type_id_eqb a a = true.
Proof.
  intros [m n]. unfold type_id_eqb. cbn.
  rewrite !Nat.eqb_refl. reflexivity.
Qed.

Lemma type_id_eqb_eq : forall a b, type_id_eqb a b = true <-> a = b.
Proof.
  intros [m1 n1] [m2 n2]. unfold type_id_eqb. cbn.
  rewrite Bool.andb_true_iff, !Nat.eqb_eq.
  split; intro H.
  - destruct H as [Hm Hn]. subst. reflexivity.
  - inversion H. auto.
Qed.

Lemma type_id_eqb_neq : forall a b, type_id_eqb a b = false <-> a <> b.
Proof.
  intros a b. rewrite <- Bool.not_true_iff_false, type_id_eqb_eq.
  reflexivity.
Qed.

Inductive FieldVisibility : Type :=
| VisPublic
| VisPrivate.

Record FieldEntry : Type := mkFieldEntry {
  field_name : nat;
  field_ty : nat;
  field_vis : FieldVisibility;
}.

Record TypeDesc : Type := mkTypeDesc {
  desc_id : TypeId;
  desc_fields : list FieldEntry;
  desc_opaque : bool;
}.

Definition field_is_public (f : FieldEntry) : bool :=
  match field_vis f with
  | VisPublic => true
  | VisPrivate => false
  end.

Definition public_view (d : TypeDesc) : TypeDesc :=
  mkTypeDesc
    (desc_id d)
    (if desc_opaque d then [] else filter field_is_public (desc_fields d))
    (desc_opaque d).

Definition client_view (requester_mod : nat) (d : TypeDesc) : TypeDesc :=
  if Nat.eqb requester_mod (tid_module (desc_id d)) then d else public_view d.

Theorem public_view_hides_private : forall d f,
  In f (desc_fields (public_view d)) -> field_vis f = VisPublic.
Proof.
  intros d f HIn.
  unfold public_view in HIn. cbn in HIn.
  destruct (desc_opaque d).
  - contradiction.
  - apply filter_In in HIn. destruct HIn as [_ Hpub].
    unfold field_is_public in Hpub.
    destruct (field_vis f); [reflexivity | discriminate].
Qed.

Theorem client_view_hides_private : forall requester_mod d f,
  requester_mod <> tid_module (desc_id d) ->
  In f (desc_fields (client_view requester_mod d)) ->
  field_vis f = VisPublic.
Proof.
  intros requester_mod d f Hdiff HIn.
  unfold client_view in HIn.
  destruct (Nat.eqb requester_mod (tid_module (desc_id d))) eqn:Heq.
  - apply Nat.eqb_eq in Heq. congruence.
  - eapply public_view_hides_private. exact HIn.
Qed.

Theorem nominal_distinct_not_equal : forall id1 id2 fields opq,
  id1 <> id2 ->
  mkTypeDesc id1 fields opq <> mkTypeDesc id2 fields opq.
Proof.
  intros id1 id2 fields opq Hneq Heq.
  inversion Heq. congruence.
Qed.

Definition Registry : Type := list (TypeId * TypeDesc).

Fixpoint lookup_desc (reg : Registry) (tid : TypeId) : option TypeDesc :=
  match reg with
  | [] => None
  | (k, d) :: rest =>
      if type_id_eqb k tid then Some d else lookup_desc rest tid
  end.

Lemma coherent_lookup_prepend : forall prefix reg tid,
  Forall (fun entry => type_id_eqb (fst entry) tid = false) prefix ->
  lookup_desc (prefix ++ reg) tid = lookup_desc reg tid.
Proof.
  intros prefix reg tid Hall.
  induction prefix as [| [k d] rest IH]; cbn.
  - reflexivity.
  - inversion Hall as [| ? ? Hhd Htl]; subst.
    cbn in Hhd. rewrite Hhd. apply IH. exact Htl.
Qed.

Lemma coherent_lookup_append_some : forall reg suffix tid d,
  lookup_desc reg tid = Some d ->
  lookup_desc (reg ++ suffix) tid = Some d.
Proof.
  intros reg suffix tid d Hfound.
  induction reg as [| [k v] rest IH]; cbn in *.
  - discriminate.
  - destruct (type_id_eqb k tid).
    + exact Hfound.
    + apply IH. exact Hfound.
Qed.

Lemma coherent_lookup_append_absent : forall reg suffix tid,
  Forall (fun entry => type_id_eqb (fst entry) tid = false) suffix ->
  lookup_desc (reg ++ suffix) tid = lookup_desc reg tid.
Proof.
  intros reg suffix tid Hall.
  induction reg as [| [k v] rest IH]; cbn.
  - induction suffix as [| [ks vs] rests IHs]; cbn.
    + reflexivity.
    + inversion Hall as [| ? ? Hhd Htl]; subst.
      cbn in Hhd. rewrite Hhd. apply IHs. exact Htl.
  - destruct (type_id_eqb k tid); [reflexivity | exact IH].
Qed.

Theorem coherent_lookup_unrelated_import : forall reg prefix suffix tid,
  Forall (fun entry => type_id_eqb (fst entry) tid = false) prefix ->
  Forall (fun entry => type_id_eqb (fst entry) tid = false) suffix ->
  lookup_desc (prefix ++ reg ++ suffix) tid = lookup_desc reg tid.
Proof.
  intros reg prefix suffix tid Hpre Hsuf.
  rewrite coherent_lookup_prepend by exact Hpre.
  apply coherent_lookup_append_absent. exact Hsuf.
Qed.

(* ================================================================= *)
(* Part 2: Hygienic Scoped Typed Construction & CBV Staging          *)
(* ================================================================= *)

Inductive Stage : Type :=
| StStatic
| StRuntime.

Definition stage_allows (binder_stage ctx_stage : Stage) : bool :=
  match binder_stage, ctx_stage with
  | StStatic, _ => true
  | StRuntime, StRuntime => true
  | StRuntime, StStatic => false
  end.

Inductive Eff : Type :=
| EffPure
| EffRead
| EffWrite.

Definition eff_le (e1 e2 : Eff) : bool :=
  match e1, e2 with
  | EffPure, _ => true
  | EffRead, EffRead => true
  | EffRead, EffWrite => true
  | EffWrite, EffWrite => true
  | _, _ => false
  end.

Definition eff_join (e1 e2 : Eff) : Eff :=
  match e1, e2 with
  | EffPure, e => e
  | e, EffPure => e
  | EffRead, EffRead => EffRead
  | _, _ => EffWrite
  end.

Inductive MTy : Type :=
| MTyNat
| MTyBool
| MTyStaticDesc
| MTyOwned
| MTyPair (a b : MTy)
| MTyFun (s : Stage) (eff : Eff) (arg ret : MTy).

Inductive MExpr : Type :=
| EVar (idx : nat)
| ENat (n : nat)
| EBool (b : bool)
| EDesc (tid : TypeId)
| ELam (s : Stage) (eff : Eff) (arg_ty : MTy) (body : MExpr)
| EApp (fn arg : MExpr)
| ELet (s : Stage) (arg_ty : MTy) (rhs body : MExpr)
| EPair (e1 e2 : MExpr)
| ECopyDesc (d : MExpr)
| EReadAndAdvance.

Definition lift_ren (r : nat -> nat) (i : nat) : nat :=
  match i with
  | 0 => 0
  | S k => S (r k)
  end.

Fixpoint rename (r : nat -> nat) (e : MExpr) : MExpr :=
  match e with
  | EVar i => EVar (r i)
  | ENat n => ENat n
  | EBool b => EBool b
  | EDesc tid => EDesc tid
  | ELam s eff t body => ELam s eff t (rename (lift_ren r) body)
  | EApp fn arg => EApp (rename r fn) (rename r arg)
  | ELet s t rhs body => ELet s t (rename r rhs) (rename (lift_ren r) body)
  | EPair e1 e2 => EPair (rename r e1) (rename r e2)
  | ECopyDesc d => ECopyDesc (rename r d)
  | EReadAndAdvance => EReadAndAdvance
  end.

Definition lift_subst (sigma : nat -> MExpr) (i : nat) : MExpr :=
  match i with
  | 0 => EVar 0
  | S k => rename S (sigma k)
  end.

Fixpoint subst (sigma : nat -> MExpr) (e : MExpr) : MExpr :=
  match e with
  | EVar i => sigma i
  | ENat n => ENat n
  | EBool b => EBool b
  | EDesc tid => EDesc tid
  | ELam s eff t body => ELam s eff t (subst (lift_subst sigma) body)
  | EApp fn arg => EApp (subst sigma fn) (subst sigma arg)
  | ELet s t rhs body => ELet s t (subst sigma rhs) (subst (lift_subst sigma) body)
  | EPair e1 e2 => EPair (subst sigma e1) (subst sigma e2)
  | ECopyDesc d => ECopyDesc (subst sigma d)
  | EReadAndAdvance => EReadAndAdvance
  end.

Definition MCtx : Type := list (Stage * MTy).

Inductive HasType (G : MCtx) (s : Stage) : Eff -> MExpr -> MTy -> Prop :=
| HTVar : forall i sb t,
    nth_error G i = Some (sb, t) ->
    stage_allows sb s = true ->
    HasType G s EffPure (EVar i) t
| HTNat : forall n,
    HasType G s EffPure (ENat n) MTyNat
| HTBool : forall b,
    HasType G s EffPure (EBool b) MTyBool
| HTDesc : forall tid,
    HasType G s EffPure (EDesc tid) MTyStaticDesc
| HTLam : forall sl eff_b arg_ty body ret_ty,
    HasType ((sl, arg_ty) :: G) sl eff_b body ret_ty ->
    HasType G s EffPure (ELam sl eff_b arg_ty body) (MTyFun sl eff_b arg_ty ret_ty)
| HTApp : forall eff1 eff2 eff_b fn arg arg_ty ret_ty,
    HasType G s eff1 fn (MTyFun s eff_b arg_ty ret_ty) ->
    HasType G s eff2 arg arg_ty ->
    HasType G s (eff_join (eff_join eff1 eff2) eff_b) (EApp fn arg) ret_ty
| HTLet : forall sb eff1 eff2 arg_ty rhs body ret_ty,
    stage_allows sb s = true ->
    HasType G sb eff1 rhs arg_ty ->
    HasType ((sb, arg_ty) :: G) s eff2 body ret_ty ->
    HasType G s (eff_join eff1 eff2) (ELet sb arg_ty rhs body) ret_ty
| HTPair : forall eff1 eff2 e1 e2 t1 t2,
    HasType G s eff1 e1 t1 ->
    HasType G s eff2 e2 t2 ->
    HasType G s (eff_join eff1 eff2) (EPair e1 e2) (MTyPair t1 t2)
| HTCopyDesc : forall eff d,
    HasType G s eff d MTyStaticDesc ->
    HasType G s eff (ECopyDesc d) (MTyPair MTyStaticDesc MTyStaticDesc)
| HTReadAndAdvance :
    s = StRuntime ->
    HasType G s EffWrite EReadAndAdvance MTyNat
| HTSubEff : forall e1 e2 expr t,
    HasType G s e1 expr t ->
    eff_le e1 e2 = true ->
    HasType G s e2 expr t.

Definition Renaming (r : nat -> nat) (G G' : MCtx) : Prop :=
  forall i entry, nth_error G i = Some entry -> nth_error G' (r i) = Some entry.

Lemma lift_ren_preserves : forall r G G' b,
  Renaming r G G' -> Renaming (lift_ren r) (b :: G) (b :: G').
Proof.
  intros r G G' b Hr [| k] entry Hnth; cbn in *.
  - exact Hnth.
  - apply Hr. exact Hnth.
Qed.

Theorem renaming_preserves_typing : forall G s eff e t,
  HasType G s eff e t ->
  forall G' r, Renaming r G G' -> HasType G' s eff (rename r e) t.
Proof.
  intros G s eff e t HT.
  induction HT; intros G' r Hr; cbn.
  - eapply HTVar; [apply Hr; exact H | exact H0].
  - apply HTNat.
  - apply HTBool.
  - apply HTDesc.
  - apply HTLam. apply IHHT. apply lift_ren_preserves. exact Hr.
  - eapply HTApp; [apply IHHT1 | apply IHHT2]; exact Hr.
  - eapply HTLet; [exact H | apply IHHT1; exact Hr |].
    apply IHHT2. apply lift_ren_preserves. exact Hr.
  - apply HTPair; [apply IHHT1 | apply IHHT2]; exact Hr.
  - apply HTCopyDesc. apply IHHT. exact Hr.
  - apply HTReadAndAdvance. exact H.
  - eapply HTSubEff; [apply IHHT; exact Hr | exact H].
Qed.

Definition Subst (sigma : nat -> MExpr) (G G' : MCtx) : Prop :=
  forall i sb s_ctx t,
    nth_error G i = Some (sb, t) ->
    stage_allows sb s_ctx = true ->
    HasType G' s_ctx EffPure (sigma i) t.

Lemma rename_shift_preserves : forall G b s eff e t,
  HasType G s eff e t -> HasType (b :: G) s eff (rename S e) t.
Proof.
  intros G b s eff e t HT.
  eapply renaming_preserves_typing; [exact HT |].
  intros i entry Hnth. cbn. exact Hnth.
Qed.

Lemma lift_subst_preserves : forall sigma G G' b,
  Subst sigma G G' -> Subst (lift_subst sigma) (b :: G) (b :: G').
Proof.
  intros sigma G G' [sb0 t0] Hs [| k] sb s_ctx t Hnth Hallow; cbn in *.
  - inversion Hnth; subst. eapply HTVar; [reflexivity | exact Hallow].
  - apply rename_shift_preserves. eapply Hs; [exact Hnth | exact Hallow].
Qed.

Theorem subst_preserves_typing : forall G s eff e t,
  HasType G s eff e t ->
  forall G' sigma, Subst sigma G G' -> HasType G' s eff (subst sigma e) t.
Proof.
  intros G s eff e t HT.
  induction HT; intros G' sigma Hs; cbn.
  - eapply Hs; [exact H | exact H0].
  - apply HTNat.
  - apply HTBool.
  - apply HTDesc.
  - apply HTLam. apply IHHT. apply lift_subst_preserves. exact Hs.
  - eapply HTApp; [apply IHHT1 | apply IHHT2]; exact Hs.
  - eapply HTLet; [exact H | apply IHHT1; exact Hs |].
    apply IHHT2. apply lift_subst_preserves. exact Hs.
  - apply HTPair; [apply IHHT1 | apply IHHT2]; exact Hs.
  - apply HTCopyDesc. apply IHHT. exact Hs.
  - apply HTReadAndAdvance. exact H.
  - eapply HTSubEff; [apply IHHT; exact Hs | exact H].
Qed.

Theorem cross_stage_leak_refused :
  ~ HasType [(StRuntime, MTyOwned)] StStatic EffPure (EVar 0) MTyOwned.
Proof.
  intro HT.
  remember [(StRuntime, MTyOwned)] as G.
  remember StStatic as st.
  remember (EVar 0) as ex.
  induction HT; try discriminate.
  - inversion Heqex; subst. cbn in H. inversion H; subst. discriminate H0.
  - apply IHHT; assumption.
Qed.

Inductive MVal : Type :=
| VNat (n : nat)
| VBool (b : bool)
| VDesc (tid : TypeId)
| VOwned
| VPair (v1 v2 : MVal)
| VClos (env : list MVal) (body : MExpr).

Inductive EvalRes : Type :=
| EvOk (v : MVal) (pos : nat)
| EvFail (pos : nat)
| EvTimeout.

Fixpoint eval_cursor
  (fuel : nat) (input : list nat) (env : list MVal) (pos : nat) (e : MExpr) : EvalRes :=
  match fuel with
  | 0 => EvTimeout
  | S fuel' =>
      match e with
      | EVar i =>
          match nth_error env i with
          | Some v => EvOk v pos
          | None => EvFail pos
          end
      | ENat n => EvOk (VNat n) pos
      | EBool b => EvOk (VBool b) pos
      | EDesc tid => EvOk (VDesc tid) pos
      | ELam _ _ _ body => EvOk (VClos env body) pos
      | EApp fn arg =>
          match eval_cursor fuel' input env pos fn with
          | EvOk (VClos cenv cbody) pos1 =>
              match eval_cursor fuel' input env pos1 arg with
              | EvOk varg pos2 => eval_cursor fuel' input (varg :: cenv) pos2 cbody
              | EvFail pos2 => EvFail pos2
              | EvTimeout => EvTimeout
              end
          | EvOk _ pos1 => EvFail pos1
          | EvFail pos1 => EvFail pos1
          | EvTimeout => EvTimeout
          end
      | ELet _ _ rhs body =>
          match eval_cursor fuel' input env pos rhs with
          | EvOk v pos1 => eval_cursor fuel' input (v :: env) pos1 body
          | EvFail pos1 => EvFail pos1
          | EvTimeout => EvTimeout
          end
      | EPair e1 e2 =>
          match eval_cursor fuel' input env pos e1 with
          | EvOk v1 pos1 =>
              match eval_cursor fuel' input env pos1 e2 with
              | EvOk v2 pos2 => EvOk (VPair v1 v2) pos2
              | EvFail pos2 => EvFail pos2
              | EvTimeout => EvTimeout
              end
          | EvFail pos1 => EvFail pos1
          | EvTimeout => EvTimeout
          end
      | ECopyDesc d =>
          match eval_cursor fuel' input env pos d with
          | EvOk (VDesc tid) pos1 => EvOk (VPair (VDesc tid) (VDesc tid)) pos1
          | EvOk _ pos1 => EvFail pos1
          | EvFail pos1 => EvFail pos1
          | EvTimeout => EvTimeout
          end
      | EReadAndAdvance =>
          match nth_error input pos with
          | Some b => EvOk (VNat b) (S pos)
          | None => EvFail pos
          end
      end
  end.

Definition cbv_zero_use_body : MExpr :=
  ELet StRuntime MTyNat EReadAndAdvance (ENat 42).

Definition cbv_two_use_body : MExpr :=
  ELet StRuntime MTyNat EReadAndAdvance (EPair (EVar 0) (EVar 0)).

Definition cbv_chained_effect_body : MExpr :=
  ELet StRuntime MTyNat EReadAndAdvance
    (ELet StRuntime MTyNat EReadAndAdvance (EPair (EVar 1) (EVar 0))).

Theorem cbv_let_bind_single_eval : forall input env pos,
  (forall b, nth_error input pos = Some b ->
    eval_cursor 10 input env pos cbv_zero_use_body = EvOk (VNat 42) (S pos) /\
    eval_cursor 10 input env pos cbv_two_use_body = EvOk (VPair (VNat b) (VNat b)) (S pos)) /\
  (nth_error input pos = None ->
    eval_cursor 10 input env pos cbv_zero_use_body = EvFail pos /\
    eval_cursor 10 input env pos cbv_two_use_body = EvFail pos /\
    eval_cursor 10 input env pos cbv_chained_effect_body = EvFail pos).
Proof.
  intros input env pos. split.
  - intros b Hsome.
    unfold cbv_zero_use_body, cbv_two_use_body. cbn.
    rewrite Hsome. split; reflexivity.
  - intros Hnone.
    unfold cbv_zero_use_body, cbv_two_use_body, cbv_chained_effect_body. cbn.
    rewrite Hnone. repeat split; reflexivity.
Qed.

Fixpoint runtime_authority (v : MVal) : nat :=
  match v with
  | VOwned => 1
  | VPair v1 v2 => runtime_authority v1 + runtime_authority v2
  | _ => 0
  end.

Theorem descriptor_copy_zero_authority : forall fuel input env pos d tid pos',
  eval_cursor fuel input env pos d = EvOk (VDesc tid) pos' ->
  eval_cursor (S fuel) input env pos (ECopyDesc d) = EvOk (VPair (VDesc tid) (VDesc tid)) pos' /\
  runtime_authority (VPair (VDesc tid) (VDesc tid)) = runtime_authority (VDesc tid) /\
  runtime_authority (VDesc tid) = 0.
Proof.
  intros fuel input env pos d tid pos' Heval.
  cbn [eval_cursor]. rewrite Heval.
  repeat split; reflexivity.
Qed.

(* ================================================================= *)
(* Part 3: Indexed Tagged-Union Wire Codec Laws                      *)
(* ================================================================= *)

Inductive Packet : Type :=
| PacketPing
| PacketData (payload : list nat).

Record WireSpec : Type := mkWireSpec {
  ws_ping_tag : nat;
  ws_data_tag : nat;
  ws_capacity : nat;
}.

Definition valid_spec (ws : WireSpec) : Prop :=
  ws_ping_tag ws < 256 /\
  ws_data_tag ws < 256 /\
  ws_ping_tag ws <> ws_data_tag ws /\
  ws_capacity ws < 256.

Definition valid_packet (ws : WireSpec) (p : Packet) : Prop :=
  match p with
  | PacketPing => True
  | PacketData payload =>
      length payload <= ws_capacity ws /\
      Forall (fun b => b < 256) payload
  end.

Definition encode_packet (ws : WireSpec) (p : Packet) : list nat :=
  match p with
  | PacketPing => [ws_ping_tag ws]
  | PacketData payload => ws_data_tag ws :: length payload :: payload
  end.

Definition decode_packet (ws : WireSpec) (bs : list nat) : option (Packet * list nat) :=
  match bs with
  | [] => None
  | tag :: rest =>
      if Nat.eqb tag (ws_ping_tag ws) then
        Some (PacketPing, rest)
      else if Nat.eqb tag (ws_data_tag ws) then
        match rest with
        | [] => None
        | len :: after_len =>
            if Nat.leb len (ws_capacity ws) then
              if Nat.leb len (length after_len) then
                let payload := firstn len after_len in
                let rem := skipn len after_len in
                if forallb (fun b => Nat.ltb b 256) payload then
                  Some (PacketData payload, rem)
                else
                  None
              else
                None
            else
              None
        end
      else
        None
  end.

Theorem codec_roundtrip : forall ws p,
  valid_spec ws ->
  valid_packet ws p ->
  decode_packet ws (encode_packet ws p) = Some (p, []).
Proof.
  intros ws [| payload] [Hping [Hdata [Hneq Hcap]]] Hpkt.
  - unfold encode_packet, decode_packet.
    rewrite Nat.eqb_refl. reflexivity.
  - destruct Hpkt as [Hlen Hbytes].
    unfold encode_packet, decode_packet.
    destruct (Nat.eqb (ws_data_tag ws) (ws_ping_tag ws)) eqn:Htag_eq.
    + apply Nat.eqb_eq in Htag_eq. congruence.
    + rewrite Nat.eqb_refl.
      apply Nat.leb_le in Hlen. rewrite Hlen.
      assert (Hself : Nat.leb (length payload) (length payload) = true)
        by (apply Nat.leb_refl).
      rewrite Hself.
      rewrite firstn_all, skipn_all.
      assert (Hfb : forallb (fun b => Nat.ltb b 256) payload = true).
      { apply forallb_forall. intros b Hin.
        rewrite Forall_forall in Hbytes. apply Nat.ltb_lt. apply Hbytes. exact Hin. }
      rewrite Hfb. reflexivity.
Qed.

Theorem codec_canonical : forall ws bs p rest,
  valid_spec ws ->
  decode_packet ws bs = Some (p, rest) ->
  encode_packet ws p ++ rest = bs.
Proof.
  intros ws [| tag after] p rest Hspec Hdec; [discriminate |].
  cbn [decode_packet] in Hdec.
  destruct (Nat.eqb tag (ws_ping_tag ws)) eqn:Hping.
  - apply Nat.eqb_eq in Hping. inversion Hdec; subst. reflexivity.
  - destruct (Nat.eqb tag (ws_data_tag ws)) eqn:Hdata; [| discriminate].
    apply Nat.eqb_eq in Hdata.
    destruct after as [| len after_len]; [discriminate |].
    destruct (Nat.leb len (ws_capacity ws)) eqn:Hcap; [| discriminate].
    destruct (Nat.leb len (length after_len)) eqn:Hlen; [| discriminate].
    destruct (forallb (fun b => Nat.ltb b 256) (firstn len after_len)) eqn:Hbytes;
      [| discriminate].
    inversion Hdec; subst.
    unfold encode_packet.
    apply Nat.leb_le in Hlen.
    rewrite firstn_length_le by exact Hlen.
    cbn [app]. rewrite firstn_skipn. reflexivity.
Qed.

Theorem codec_rejects_oversized : forall ws len after_len,
  valid_spec ws ->
  ws_capacity ws < len ->
  decode_packet ws (ws_data_tag ws :: len :: after_len) = None.
Proof.
  intros ws len after_len [_ [_ [Hneq _]]] Hover.
  cbn [decode_packet].
  destruct (Nat.eqb (ws_data_tag ws) (ws_ping_tag ws)) eqn:Hping.
  - apply Nat.eqb_eq in Hping. congruence.
  - rewrite Nat.eqb_refl.
    assert (Hgt : Nat.leb len (ws_capacity ws) = false)
      by (apply Nat.leb_gt; exact Hover).
    rewrite Hgt. reflexivity.
Qed.

Theorem codec_rejects_truncated : forall ws,
  valid_spec ws ->
  decode_packet ws [] = None /\
  decode_packet ws [ws_data_tag ws] = None /\
  (forall len after_len,
    length after_len < len ->
    decode_packet ws (ws_data_tag ws :: len :: after_len) = None).
Proof.
  intros ws [_ [_ [Hneq _]]].
  repeat split.
  - cbn [decode_packet].
    destruct (Nat.eqb (ws_data_tag ws) (ws_ping_tag ws)) eqn:Hping.
    + apply Nat.eqb_eq in Hping. congruence.
    + rewrite Nat.eqb_refl. reflexivity.
  - intros len after_len Hshort.
    cbn [decode_packet].
    destruct (Nat.eqb (ws_data_tag ws) (ws_ping_tag ws)) eqn:Hping.
    + apply Nat.eqb_eq in Hping. congruence.
    + rewrite Nat.eqb_refl.
      destruct (Nat.leb len (ws_capacity ws)); [| reflexivity].
      assert (Hlt : Nat.leb len (length after_len) = false)
        by (apply Nat.leb_gt; exact Hshort).
      rewrite Hlt. reflexivity.
Qed.

Theorem codec_rejects_bad_tag : forall ws tag rest,
  tag <> ws_ping_tag ws ->
  tag <> ws_data_tag ws ->
  decode_packet ws (tag :: rest) = None.
Proof.
  intros ws tag rest Hnp Hnd.
  cbn [decode_packet].
  apply Nat.eqb_neq in Hnp. rewrite Hnp.
  apply Nat.eqb_neq in Hnd. rewrite Hnd.
  reflexivity.
Qed.

(* ================================================================= *)
(* Part 4: Dependent Binder Telescopes & Universe Preservation       *)
(* ================================================================= *)

Inductive DepBinderKind : Type :=
| DBPi
| DBSigma.

Inductive DExpr : Type :=
| DVar (idx : nat)
| DSort (u : nat)
| DBase (tag : nat)
| DPi (s : Stage) (u1 u2 : nat) (dom cod : DExpr)
| DSigma (s : Stage) (u1 u2 : nat) (dom cod : DExpr)
| DLam (s : Stage) (u : nat) (dom body : DExpr)
| DApp (fn arg : DExpr)
| DPair (fst snd : DExpr).

Fixpoint drename (r : nat -> nat) (e : DExpr) : DExpr :=
  match e with
  | DVar i => DVar (r i)
  | DSort u => DSort u
  | DBase k => DBase k
  | DPi s u1 u2 dom cod => DPi s u1 u2 (drename r dom) (drename (lift_ren r) cod)
  | DSigma s u1 u2 dom cod => DSigma s u1 u2 (drename r dom) (drename (lift_ren r) cod)
  | DLam s u dom body => DLam s u (drename r dom) (drename (lift_ren r) body)
  | DApp fn arg => DApp (drename r fn) (drename r arg)
  | DPair a b => DPair (drename r a) (drename r b)
  end.

Definition dlift_subst (sigma : nat -> DExpr) (i : nat) : DExpr :=
  match i with
  | 0 => DVar 0
  | S k => drename S (sigma k)
  end.

Fixpoint dsubst (sigma : nat -> DExpr) (e : DExpr) : DExpr :=
  match e with
  | DVar i => sigma i
  | DSort u => DSort u
  | DBase k => DBase k
  | DPi s u1 u2 dom cod => DPi s u1 u2 (dsubst sigma dom) (dsubst (dlift_subst sigma) cod)
  | DSigma s u1 u2 dom cod => DSigma s u1 u2 (dsubst sigma dom) (dsubst (dlift_subst sigma) cod)
  | DLam s u dom body => DLam s u (dsubst sigma dom) (dsubst (dlift_subst sigma) body)
  | DApp fn arg => DApp (dsubst sigma fn) (dsubst sigma arg)
  | DPair a b => DPair (dsubst sigma a) (dsubst sigma b)
  end.

Definition dsingle (arg : DExpr) (i : nat) : DExpr :=
  match i with
  | 0 => arg
  | S k => DVar k
  end.

Lemma drename_ext : forall r1 r2 e,
  (forall i, r1 i = r2 i) ->
  drename r1 e = drename r2 e.
Proof.
  intros r1 r2 e Hext.
  revert r1 r2 Hext.
  induction e; intros r1 r2 Hext; cbn; f_equal; auto.
  - apply IHe2. intros [| k]; cbn; [reflexivity | f_equal; apply Hext].
  - apply IHe2. intros [| k]; cbn; [reflexivity | f_equal; apply Hext].
  - apply IHe2. intros [| k]; cbn; [reflexivity | f_equal; apply Hext].
Qed.

Lemma dsubst_ext : forall s1 s2 e,
  (forall i, s1 i = s2 i) ->
  dsubst s1 e = dsubst s2 e.
Proof.
  intros s1 s2 e Hext.
  revert s1 s2 Hext.
  induction e; intros s1 s2 Hext; cbn; f_equal; auto.
  - apply IHe2. intros [| k]; cbn; [reflexivity | f_equal; apply Hext].
  - apply IHe2. intros [| k]; cbn; [reflexivity | f_equal; apply Hext].
  - apply IHe2. intros [| k]; cbn; [reflexivity | f_equal; apply Hext].
Qed.

Lemma drename_drename : forall r1 r2 e,
  drename r1 (drename r2 e) = drename (fun i => r1 (r2 i)) e.
Proof.
  intros r1 r2 e. revert r1 r2.
  induction e; intros r1 r2; cbn; f_equal; auto.
  - rewrite IHe2. apply drename_ext. intros [| k]; reflexivity.
  - rewrite IHe2. apply drename_ext. intros [| k]; reflexivity.
  - rewrite IHe2. apply drename_ext. intros [| k]; reflexivity.
Qed.

Lemma drename_dsubst : forall r sigma e,
  drename r (dsubst sigma e) = dsubst (fun i => drename r (sigma i)) e.
Proof.
  intros r sigma e. revert r sigma.
  induction e; intros r sigma; cbn; f_equal; auto.
  - rewrite IHe2. apply dsubst_ext. intros [| k]; cbn; [reflexivity |].
    rewrite !drename_drename. apply drename_ext. intro i. reflexivity.
  - rewrite IHe2. apply dsubst_ext. intros [| k]; cbn; [reflexivity |].
    rewrite !drename_drename. apply drename_ext. intro i. reflexivity.
  - rewrite IHe2. apply dsubst_ext. intros [| k]; cbn; [reflexivity |].
    rewrite !drename_drename. apply drename_ext. intro i. reflexivity.
Qed.

Lemma dsubst_drename : forall sigma r e,
  dsubst sigma (drename r e) = dsubst (fun i => sigma (r i)) e.
Proof.
  intros sigma r e. revert sigma r.
  induction e; intros sigma r; cbn; f_equal; auto.
  - rewrite IHe2. apply dsubst_ext. intros [| k]; reflexivity.
  - rewrite IHe2. apply dsubst_ext. intros [| k]; reflexivity.
  - rewrite IHe2. apply dsubst_ext. intros [| k]; reflexivity.
Qed.

Lemma dsubst_dsubst : forall s1 s2 e,
  dsubst s1 (dsubst s2 e) = dsubst (fun i => dsubst s1 (s2 i)) e.
Proof.
  intros s1 s2 e. revert s1 s2.
  induction e; intros s1 s2; cbn; f_equal; auto.
  - rewrite IHe2. apply dsubst_ext. intros [| k]; cbn; [reflexivity |].
    rewrite dsubst_drename, drename_dsubst. apply dsubst_ext. intro i. reflexivity.
  - rewrite IHe2. apply dsubst_ext. intros [| k]; cbn; [reflexivity |].
    rewrite dsubst_drename, drename_dsubst. apply dsubst_ext. intro i. reflexivity.
  - rewrite IHe2. apply dsubst_ext. intros [| k]; cbn; [reflexivity |].
    rewrite dsubst_drename, drename_dsubst. apply dsubst_ext. intro i. reflexivity.
Qed.

Lemma dsubst_id : forall e,
  dsubst DVar e = e.
Proof.
  intro e. induction e; cbn; f_equal; auto.
  - transitivity (dsubst DVar e2); [| exact IHe2].
    apply dsubst_ext. intros [| k]; reflexivity.
  - transitivity (dsubst DVar e2); [| exact IHe2].
    apply dsubst_ext. intros [| k]; reflexivity.
  - transitivity (dsubst DVar e2); [| exact IHe2].
    apply dsubst_ext. intros [| k]; reflexivity.
Qed.

Lemma dsubst_single_comm : forall sigma arg cod,
  dsubst sigma (dsubst (dsingle arg) cod) =
  dsubst (dsingle (dsubst sigma arg)) (dsubst (dlift_subst sigma) cod).
Proof.
  intros sigma arg cod.
  rewrite !dsubst_dsubst.
  apply dsubst_ext. intros [| k]; cbn; [reflexivity |].
  rewrite dsubst_drename. cbn.
  symmetry. apply dsubst_id.
Qed.

Definition DCtx : Type := list (Stage * nat * DExpr).

Inductive DHasType (G : DCtx) (s : Stage) : DExpr -> DExpr -> Prop :=
| DHTVar : forall i sb u T,
    nth_error G i = Some (sb, u, T) ->
    stage_allows sb s = true ->
    DHasType G s (DVar i) (drename (fun k => k + S i) T)
| DHTSort : forall u,
    DHasType G s (DSort u) (DSort (S u))
| DHTBase : forall k,
    DHasType G s (DBase k) (DSort 0)
| DHTPi : forall sb u1 u2 dom cod,
    DHasType G sb dom (DSort u1) ->
    DHasType ((sb, u1, dom) :: G) s cod (DSort u2) ->
    DHasType G s (DPi sb u1 u2 dom cod) (DSort (Nat.max u1 u2))
| DHTSigma : forall sb u1 u2 dom cod,
    DHasType G sb dom (DSort u1) ->
    DHasType ((sb, u1, dom) :: G) s cod (DSort u2) ->
    DHasType G s (DSigma sb u1 u2 dom cod) (DSort (Nat.max u1 u2))
| DHTLam : forall sb u1 u2 dom body cod,
    DHasType G sb dom (DSort u1) ->
    DHasType ((sb, u1, dom) :: G) sb body cod ->
    DHasType ((sb, u1, dom) :: G) sb cod (DSort u2) ->
    DHasType G s (DLam sb u1 dom body) (DPi sb u1 u2 dom cod)
| DHTApp : forall u1 u2 fn arg dom cod,
    DHasType G s fn (DPi s u1 u2 dom cod) ->
    DHasType G s arg dom ->
    DHasType G s (DApp fn arg) (dsubst (dsingle arg) cod)
| DHTPair : forall sb u1 u2 a b dom cod,
    DHasType G sb a dom ->
    DHasType G s b (dsubst (dsingle a) cod) ->
    DHasType G sb dom (DSort u1) ->
    DHasType ((sb, u1, dom) :: G) s cod (DSort u2) ->
    DHasType G s (DPair a b) (DSigma sb u1 u2 dom cod).

Definition DRenaming (r : nat -> nat) (G G' : DCtx) : Prop :=
  forall i sb u T,
    nth_error G i = Some (sb, u, T) ->
    exists T',
      nth_error G' (r i) = Some (sb, u, T') /\
      drename (fun k => k + S (r i)) T' = drename r (drename (fun k => k + S i) T).

Lemma dlift_ren_preserves : forall r G G' sb u dom,
  DRenaming r G G' ->
  DRenaming (lift_ren r) ((sb, u, dom) :: G) ((sb, u, drename r dom) :: G').
Proof.
  intros r G G' sb u dom Hr [| k] sb' u' T Hnth; cbn in *.
  - inversion Hnth; subst.
    exists (drename r T). split; [reflexivity |].
    rewrite !drename_drename. apply drename_ext. intro j.
    rewrite !Nat.add_1_r. reflexivity.
  - destruct (Hr k sb' u' T Hnth) as [T' [Hnth' Heq]].
    exists T'. split; [exact Hnth' |].
    transitivity (drename S (drename (fun m => m + S (r k)) T')).
    + rewrite drename_drename. apply drename_ext. intro m.
      rewrite Nat.add_succ_r. reflexivity.
    + rewrite Heq, !drename_drename.
      apply drename_ext. intro j.
      symmetry. rewrite Nat.add_succ_r. reflexivity.
Qed.

Theorem drename_preserves_typing : forall G s e T,
  DHasType G s e T ->
  forall G' r, DRenaming r G G' -> DHasType G' s (drename r e) (drename r T).
Proof.
  intros G s e T HT.
  induction HT; intros G' r Hr; cbn.
  - destruct (Hr i sb u T H) as [T' [Hnth' Heq]].
    rewrite <- Heq.
    eapply DHTVar; [exact Hnth' | exact H0].
  - apply DHTSort.
  - apply DHTBase.
  - apply DHTPi; [apply IHHT1; exact Hr |].
    apply IHHT2. apply dlift_ren_preserves. exact Hr.
  - apply DHTSigma; [apply IHHT1; exact Hr |].
    apply IHHT2. apply dlift_ren_preserves. exact Hr.
  - apply DHTLam.
    + apply IHHT1; exact Hr.
    + apply IHHT2. apply dlift_ren_preserves. exact Hr.
    + apply IHHT3. apply dlift_ren_preserves. exact Hr.
  - rewrite drename_dsubst.
    assert (Hdsub : dsubst (fun i => drename r (dsingle arg i)) cod =
                    dsubst (dsingle (drename r arg)) (drename (lift_ren r) cod)).
    { rewrite dsubst_drename. apply dsubst_ext. intros [| k]; reflexivity. }
    rewrite Hdsub.
    eapply DHTApp; [apply IHHT1 | apply IHHT2]; exact Hr.
  - apply DHTPair with (dom := drename r dom) (cod := drename (lift_ren r) cod).
    + apply IHHT1; exact Hr.
    + pose proof (IHHT2 G' r Hr) as H2.
      rewrite drename_dsubst in H2.
      assert (Hpair : dsubst (fun i => drename r (dsingle a i)) cod =
                      dsubst (dsingle (drename r a)) (drename (lift_ren r) cod)).
      { rewrite dsubst_drename. apply dsubst_ext. intros [| k]; reflexivity. }
      rewrite <- Hpair. exact H2.
    + apply IHHT3; exact Hr.
    + apply IHHT4. apply dlift_ren_preserves. exact Hr.
Qed.

Lemma drename_shift_preserves : forall G b s e T,
  DHasType G s e T -> DHasType (b :: G) s (drename S e) (drename S T).
Proof.
  intros G b s e T HT.
  eapply drename_preserves_typing; [exact HT |].
  intros i sb u Ti Hnth.
  exists Ti. split; [exact Hnth |].
  rewrite drename_drename. apply drename_ext. intro k.
  rewrite Nat.add_succ_r. reflexivity.
Qed.

Definition DSubst (sigma : nat -> DExpr) (G G' : DCtx) : Prop :=
  forall i sb u T s_ctx,
    nth_error G i = Some (sb, u, T) ->
    stage_allows sb s_ctx = true ->
    DHasType G' s_ctx (sigma i) (dsubst sigma (drename (fun k => k + S i) T)).

Lemma dlift_subst_preserves : forall sigma G G' sb u dom,
  DSubst sigma G G' ->
  DSubst (dlift_subst sigma) ((sb, u, dom) :: G) ((sb, u, dsubst sigma dom) :: G').
Proof.
  intros sigma G G' sb0 u0 dom Hs [| k] sb u T s_ctx Hnth Hallow; cbn in *.
  - inversion Hnth; subst.
    assert (Heq : dsubst (dlift_subst sigma) (drename (fun j => j + 1) T) =
                  drename (fun j => j + 1) (dsubst sigma T)).
    { rewrite dsubst_drename, drename_dsubst.
      apply dsubst_ext. intro j.
      rewrite Nat.add_1_r. cbn.
      apply drename_ext. intro m.
      symmetry. apply Nat.add_1_r. }
    rewrite Heq.
    eapply DHTVar; [reflexivity | exact Hallow].
  - pose proof (Hs k sb u T s_ctx Hnth Hallow) as Hsub.
    pose proof (drename_shift_preserves G' (sb0, u0, dsubst sigma dom) s_ctx (sigma k)
                  (dsubst sigma (drename (fun j => j + S k) T)) Hsub) as Hshift.
    assert (Heq : drename S (dsubst sigma (drename (fun j => j + S k) T)) =
                  dsubst (dlift_subst sigma) (drename (fun j => j + S (S k)) T)).
    { rewrite drename_dsubst, !dsubst_drename.
      apply dsubst_ext. intro j.
      symmetry. rewrite Nat.add_succ_r. reflexivity. }
    rewrite <- Heq. exact Hshift.
Qed.

Theorem dsubst_preserves_typing : forall G s e T,
  DHasType G s e T ->
  forall G' sigma, DSubst sigma G G' -> DHasType G' s (dsubst sigma e) (dsubst sigma T).
Proof.
  intros G s e T HT.
  induction HT; intros G' sigma Hs; cbn.
  - eapply Hs; [exact H | exact H0].
  - apply DHTSort.
  - apply DHTBase.
  - apply DHTPi; [apply IHHT1; exact Hs |].
    apply IHHT2. apply dlift_subst_preserves. exact Hs.
  - apply DHTSigma; [apply IHHT1; exact Hs |].
    apply IHHT2. apply dlift_subst_preserves. exact Hs.
  - apply DHTLam.
    + apply IHHT1; exact Hs.
    + apply IHHT2. apply dlift_subst_preserves. exact Hs.
    + apply IHHT3. apply dlift_subst_preserves. exact Hs.
  - rewrite dsubst_single_comm.
    eapply DHTApp; [apply IHHT1 | apply IHHT2]; exact Hs.
  - apply DHTPair with (dom := dsubst sigma dom) (cod := dsubst (dlift_subst sigma) cod).
    + apply IHHT1; exact Hs.
    + pose proof (IHHT2 G' sigma Hs) as H2.
      rewrite dsubst_single_comm in H2. exact H2.
    + apply IHHT3; exact Hs.
    + apply IHHT4. apply dlift_subst_preserves. exact Hs.
Qed.

Record DepBinderRow : Type := mkDepBinderRow {
  dbr_kind : DepBinderKind;
  dbr_stage : Stage;
  dbr_univ : nat;
  dbr_ty : DExpr;
}.

Fixpoint extend_dctx (G : DCtx) (tel : list DepBinderRow) : DCtx :=
  match tel with
  | [] => G
  | row :: rest => extend_dctx ((dbr_stage row, dbr_univ row, dbr_ty row) :: G) rest
  end.

Fixpoint DepTelescopeWF (G : DCtx) (tel : list DepBinderRow) : Prop :=
  match tel with
  | [] => True
  | row :: rest =>
      DHasType G (dbr_stage row) (dbr_ty row) (DSort (dbr_univ row)) /\
      DepTelescopeWF ((dbr_stage row, dbr_univ row, dbr_ty row) :: G) rest
  end.

Fixpoint rename_telescope (r : nat -> nat) (tel : list DepBinderRow) : list DepBinderRow :=
  match tel with
  | [] => []
  | row :: rest =>
      mkDepBinderRow (dbr_kind row) (dbr_stage row) (dbr_univ row) (drename r (dbr_ty row))
      :: rename_telescope (lift_ren r) rest
  end.

Fixpoint subst_telescope (sigma : nat -> DExpr) (tel : list DepBinderRow) : list DepBinderRow :=
  match tel with
  | [] => []
  | row :: rest =>
      mkDepBinderRow (dbr_kind row) (dbr_stage row) (dbr_univ row) (dsubst sigma (dbr_ty row))
      :: subst_telescope (dlift_subst sigma) rest
  end.

Fixpoint lift_ren_n (n : nat) (r : nat -> nat) : nat -> nat :=
  match n with
  | 0 => r
  | S k => lift_ren_n k (lift_ren r)
  end.

Fixpoint lift_subst_n (n : nat) (sigma : nat -> DExpr) : nat -> DExpr :=
  match n with
  | 0 => sigma
  | S k => lift_subst_n k (dlift_subst sigma)
  end.

Lemma rename_telescope_preserves_meta : forall r tel,
  map dbr_univ (rename_telescope r tel) = map dbr_univ tel /\
  map dbr_kind (rename_telescope r tel) = map dbr_kind tel.
Proof.
  intros r tel. revert r.
  induction tel as [| row rest IH]; intro r; cbn.
  - split; reflexivity.
  - destruct (IH (lift_ren r)) as [Hu Hk].
    rewrite Hu, Hk. split; reflexivity.
Qed.

Lemma subst_telescope_preserves_meta : forall sigma tel,
  map dbr_univ (subst_telescope sigma tel) = map dbr_univ tel /\
  map dbr_kind (subst_telescope sigma tel) = map dbr_kind tel.
Proof.
  intros sigma tel. revert sigma.
  induction tel as [| row rest IH]; intro sigma; cbn.
  - split; reflexivity.
  - destruct (IH (dlift_subst sigma)) as [Hu Hk].
    rewrite Hu, Hk. split; reflexivity.
Qed.

Theorem dep_telescope_wf_preserved_by_rename : forall tel G G' r,
  DepTelescopeWF G tel ->
  DRenaming r G G' ->
  DepTelescopeWF G' (rename_telescope r tel) /\
  DRenaming (lift_ren_n (length tel) r) (extend_dctx G tel) (extend_dctx G' (rename_telescope r tel)) /\
  map dbr_univ (rename_telescope r tel) = map dbr_univ tel /\
  map dbr_kind (rename_telescope r tel) = map dbr_kind tel.
Proof.
  intro tel.
  induction tel as [| row rest IH]; intros G G' r Hwf Hr; cbn in *.
  - repeat split; try assumption; reflexivity.
  - destruct Hwf as [Hrow Hrest].
    assert (Hrow' : DHasType G' (dbr_stage row) (drename r (dbr_ty row)) (DSort (dbr_univ row))).
    { change (DSort (dbr_univ row)) with (drename r (DSort (dbr_univ row))).
      eapply drename_preserves_typing; [exact Hrow | exact Hr]. }
    pose proof (dlift_ren_preserves r G G' (dbr_stage row) (dbr_univ row) (dbr_ty row) Hr) as Hr1.
    destruct (IH ((dbr_stage row, dbr_univ row, dbr_ty row) :: G)
                 ((dbr_stage row, dbr_univ row, drename r (dbr_ty row)) :: G')
                 (lift_ren r) Hrest Hr1) as [Hrest' [Hren' [Hu Hk]]].
    repeat split; try assumption.
    + rewrite Hu. reflexivity.
    + rewrite Hk. reflexivity.
Qed.

Theorem dep_telescope_subst_preserves_typing : forall tel G G' sigma s e T,
  DepTelescopeWF G tel ->
  DSubst sigma G G' ->
  DHasType (extend_dctx G tel) s e T ->
  DepTelescopeWF G' (subst_telescope sigma tel) /\
  DSubst (lift_subst_n (length tel) sigma) (extend_dctx G tel) (extend_dctx G' (subst_telescope sigma tel)) /\
  DHasType (extend_dctx G' (subst_telescope sigma tel)) s
    (dsubst (lift_subst_n (length tel) sigma) e)
    (dsubst (lift_subst_n (length tel) sigma) T) /\
  map dbr_univ (subst_telescope sigma tel) = map dbr_univ tel /\
  map dbr_kind (subst_telescope sigma tel) = map dbr_kind tel.
Proof.
  intro tel.
  induction tel as [| row rest IH]; intros G G' sigma s e T Hwf Hs HT; cbn in *.
  - repeat split; try assumption; try reflexivity.
    eapply dsubst_preserves_typing; [exact HT | exact Hs].
  - destruct Hwf as [Hrow Hrest].
    assert (Hrow' : DHasType G' (dbr_stage row) (dsubst sigma (dbr_ty row)) (DSort (dbr_univ row))).
    { change (DSort (dbr_univ row)) with (dsubst sigma (DSort (dbr_univ row))).
      eapply dsubst_preserves_typing; [exact Hrow | exact Hs]. }
    pose proof (dlift_subst_preserves sigma G G' (dbr_stage row) (dbr_univ row) (dbr_ty row) Hs) as Hs1.
    destruct (IH ((dbr_stage row, dbr_univ row, dbr_ty row) :: G)
                 ((dbr_stage row, dbr_univ row, dsubst sigma (dbr_ty row)) :: G')
                 (dlift_subst sigma) s e T Hrest Hs1 HT)
      as [Hrest' [Hsub' [HT' [Hu Hk]]]].
    repeat split; try assumption.
    + rewrite Hu. reflexivity.
    + rewrite Hk. reflexivity.
Qed.

(* ================================================================= *)
(* Part 5: Capture, Effect & Exit-Obligation Preservation            *)
(* ================================================================= *)

Record FragMeta : Type := mkFragMeta {
  fm_captures : list nat;
  fm_eff : Eff;
  fm_exits : list nat;
}.

Definition compose_frag (f1 f2 : FragMeta) : FragMeta :=
  mkFragMeta
    (fm_captures f1 ++ fm_captures f2)
    (eff_join (fm_eff f1) (fm_eff f2))
    (fm_exits f1 ++ fm_exits f2).

Definition preserves_exits (required actual : list nat) : Prop :=
  forall ob, In ob required -> In ob actual.

Lemma eff_le_join_l : forall e1 e2, eff_le e1 (eff_join e1 e2) = true.
Proof.
  intros [] []; reflexivity.
Qed.

Lemma eff_le_join_r : forall e1 e2, eff_le e2 (eff_join e1 e2) = true.
Proof.
  intros [] []; reflexivity.
Qed.

Theorem hygienic_compose_preserves_effects_and_exits :
  forall f1 f2 G s rhs body t1 t2,
    HasType G s (fm_eff f1) rhs t1 ->
    HasType ((s, t1) :: G) s (fm_eff f2) body t2 ->
    eff_le (fm_eff f1) (fm_eff (compose_frag f1 f2)) = true /\
    eff_le (fm_eff f2) (fm_eff (compose_frag f1 f2)) = true /\
    (forall c, In c (fm_captures f1) \/ In c (fm_captures f2) <->
               In c (fm_captures (compose_frag f1 f2))) /\
    preserves_exits (fm_exits f1) (fm_exits (compose_frag f1 f2)) /\
    preserves_exits (fm_exits f2) (fm_exits (compose_frag f1 f2)) /\
    (forall dropped ob,
      In ob (fm_exits f1 ++ fm_exits f2) ->
      ~ In ob dropped ->
      ~ preserves_exits (fm_exits (compose_frag f1 f2)) dropped) /\
    HasType G s (fm_eff (compose_frag f1 f2)) (ELet s t1 rhs body) t2.
Proof.
  intros f1 f2 G s rhs body t1 t2 Hrhs Hbody.
  unfold compose_frag, preserves_exits. cbn.
  repeat split.
  - apply eff_le_join_l.
  - apply eff_le_join_r.
  - intro H. apply in_or_app. exact H.
  - intro H. apply in_app_or. exact H.
  - intros ob Hin. apply in_or_app. left. exact Hin.
  - intros ob Hin. apply in_or_app. right. exact Hin.
  - intros dropped ob Hin Hnot Hpres. apply Hnot. apply Hpres. exact Hin.
  - eapply HTLet; [destruct s; reflexivity | exact Hrhs | exact Hbody].
Qed.

(* ================================================================= *)
(* Part 6: Stage-Sound Closed Constant Lifting                       *)
(* ================================================================= *)

Inductive ClosedConst : MExpr -> MTy -> Prop :=
| CCNat : forall n, ClosedConst (ENat n) MTyNat
| CCBool : forall b, ClosedConst (EBool b) MTyBool
| CCDesc : forall tid, ClosedConst (EDesc tid) MTyStaticDesc
| CCPair : forall e1 e2 t1 t2,
    ClosedConst e1 t1 ->
    ClosedConst e2 t2 ->
    ClosedConst (EPair e1 e2) (MTyPair t1 t2).

Fixpoint mexpr_depth (e : MExpr) : nat :=
  match e with
  | EPair e1 e2 => S (Nat.max (mexpr_depth e1) (mexpr_depth e2))
  | _ => 1
  end.

Theorem closed_const_lift_sound : forall e t,
  ClosedConst e t ->
  HasType [] StStatic EffPure e t /\
  (forall G s, HasType G s EffPure e t) /\
  (forall fuel input env pos,
    mexpr_depth e <= fuel ->
    exists v, eval_cursor fuel input env pos e = EvOk v pos /\ runtime_authority v = 0) /\
  ~ ClosedConst (EVar 0) MTyOwned /\
  ~ ClosedConst EReadAndAdvance MTyNat.
Proof.
  intros e t HCC.
  assert (Hev : forall fuel input env pos,
    mexpr_depth e <= fuel ->
    exists v, eval_cursor fuel input env pos e = EvOk v pos /\ runtime_authority v = 0).
  { induction HCC; intros fuel input env pos Hfuel; cbn in Hfuel.
    - destruct fuel as [| fuel']; [inversion Hfuel |].
      cbn. exists (VNat n). split; reflexivity.
    - destruct fuel as [| fuel']; [inversion Hfuel |].
      cbn. exists (VBool b). split; reflexivity.
    - destruct fuel as [| fuel']; [inversion Hfuel |].
      cbn. exists (VDesc tid). split; reflexivity.
    - destruct fuel as [| fuel']; [inversion Hfuel |].
      assert (Hd1 : mexpr_depth e1 <= fuel').
      { apply le_S_n in Hfuel. eapply Nat.le_trans; [apply Nat.le_max_l | exact Hfuel]. }
      assert (Hd2 : mexpr_depth e2 <= fuel').
      { apply le_S_n in Hfuel. eapply Nat.le_trans; [apply Nat.le_max_r | exact Hfuel]. }
      destruct (IHHCC1 fuel' input env pos Hd1) as [v1 [Hv1 Ha1]].
      destruct (IHHCC2 fuel' input env pos Hd2) as [v2 [Hv2 Ha2]].
      cbn [eval_cursor]. rewrite Hv1, Hv2.
      exists (VPair v1 v2). cbn. rewrite Ha1, Ha2. split; reflexivity. }
  assert (Hty : forall G s, HasType G s EffPure e t).
  { clear Hev. induction HCC; intros G s.
    - apply HTNat.
    - apply HTBool.
    - apply HTDesc.
    - change EffPure with (eff_join EffPure EffPure).
      apply HTPair; [apply IHHCC1 | apply IHHCC2]. }
  repeat split.
  - apply Hty.
  - exact Hty.
  - exact Hev.
  - intro Hbad. inversion Hbad.
  - intro Hbad. inversion Hbad.
Qed.

End MetaHygiene.
