(* SPDX-License-Identifier: Apache-2.0 *)
(* Account for [Stage 0 accesses](native_stage0_trace.v#traced) on the
   [ordered byte histories](packet_entry_bridge.v#Stores) of a caller. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
Require Import native_stage0_ir native_stage0_trace packet_entry_bridge.
Import NativeStage0IR StageTrace ListNotations.
Local Open Scope nat_scope.

Module StageAuthority.
Module B := PacketEntryBridge.

Definition granted roots (write : bool) a :=
  exists c, In c roots /\ cap_tag c = true /\
    (if write then cap_perm_write c else cap_perm_read c) = true /\
    cap_base c <= a < cap_base c + cap_length c.

Definition licensed roots e :=
  match e with
  | Read a _ => granted roots false a
  | Write a _ => granted roots true a
  end.

Lemma from_root roots c a (write : bool) :
  val_bounded_by_roots roots (VCap c) ->
  cap_tag c && (if write then cap_perm_write c else cap_perm_read c) &&
    (cap_base c <=? a) && (a <? cap_base c + cap_length c) = true ->
  granted roots write a.
Proof.
  intros bounded tests. repeat rewrite andb_true_iff in tests.
  destruct tests as [[[tagged mode] lo] hi].
  apply Nat.leb_le in lo. apply Nat.ltb_lt in hi.
  destruct (bounded tagged) as [r [member auth]].
  destruct (auth tagged) as [tag [rd [wr [start stop]]]].
  exists r. split; [exact member|]. split; [exact tag|]. split; [destruct write; auto|lia].
Qed.

Lemma outcome env depth code st log r seen :
  traced depth env code st log = Some (r, seen) ->
  eval_stage0 depth env code st = Some r.
Proof. intros E. rewrite <- (forget_events depth env code st log), E. reflexivity. Qed.

(* Include every successful access before an error or trap. In particular
   a redundant load or a store of the previous byte still needs authority. *)
Theorem trace_authority roots env depth code st log r seen :
  state_caps_bounded roots st ->
  Forall (licensed roots) log ->
  traced depth env code st log = Some (r, seen) ->
  Forall (licensed roots) seen.
Proof.
  revert code st log r seen. induction depth as [|n IH];
    intros code st log r seen caps prior run; [discriminate|].
  destruct code; cbn [traced eval_stage0] in run.
  all: try solve [
    repeat match type of run with
    | context [eval_expr ?regs ?e] => destruct (eval_expr regs e)
    | context [st_regs ?s ?i] => destruct (st_regs s i)
    | context [st_slots ?s ?i] => destruct (st_slots s i) as [[] []]
    | context [eval_cap_op ?op ?c] => destruct (eval_cap_op op c)
    end;
    injection run as <- <-; exact prior].
  - destruct (eval_expr _ _) as [i|] eqn:E; [|injection run as <- <-; exact prior].
    destruct (st_regs st cap_reg) as [|cap] eqn:C; [injection run as <- <-; exact prior|].
    destruct (_ && _)%bool eqn:H; [|injection run as <- <-; exact prior].
    cbn [option_map leaf] in run. rewrite C, E in run.
    injection run as <- <-. constructor; [|exact prior].
    pose proof (proj1 caps cap_reg) as V. rewrite C in V. exact (from_root _ _ _ false V H).
  - destruct (eval_expr _ idx) as [i|] eqn:E; [|injection run as <- <-; exact prior].
    destruct (eval_expr _ val) as [v|]; [|injection run as <- <-; exact prior].
    destruct (st_regs st cap_reg) as [|cap] eqn:C; [injection run as <- <-; exact prior|].
    destruct (_ && _)%bool eqn:H; [|injection run as <- <-; exact prior].
    cbn [option_map leaf] in run. rewrite C, E in run.
    injection run as <- <-. constructor; [|exact prior].
    pose proof (proj1 caps cap_reg) as V. rewrite C in V. exact (from_root _ _ _ true V H).
  - destruct (traced n env code1 st log) as [[first mid]|] eqn:E; [|discriminate].
    pose proof (IH _ _ _ _ _ caps prior E) as prefix.
    pose proof (stage0_capability_no_forgery _ _ _ _ _ _ caps (outcome _ _ _ _ _ _ _ E)) as next.
    destruct first; [eapply IH; eassumption|injection run as <- <-; exact prefix|injection run as <- <-; exact prefix].
  - destruct (eval_expr _ _); [eapply IH; eassumption|injection run as <- <-; exact prior].
  - destruct bound as [|bound]; [injection run as <- <-; exact prior|].
    destruct (eval_expr _ _) as [v|]; [|injection run as <- <-; exact prior].
    destruct (N.eqb v 0); [injection run as <- <-; exact prior|].
    destruct (traced n env code st log) as [[first mid]|] eqn:E; [|discriminate].
    pose proof (IH _ _ _ _ _ caps prior E) as prefix.
    pose proof (stage0_capability_no_forgery _ _ _ _ _ _ caps (outcome _ _ _ _ _ _ _ E)) as next.
    destruct first; [eapply IH; eassumption|injection run as <- <-; exact prefix|injection run as <- <-; exact prefix].
  - destruct (traced n env code _ log) as [[first mid]|] eqn:E; [|discriminate].
    injection run as <- <-. eapply IH; [|exact prior|exact E].
    split; [exact (proj1 caps)|intro; exact I].
  - destruct (env callee) as [[kinds body] src].
    destruct (traced n env body _ log) as [[first mid]|] eqn:E; [|discriminate].
    injection run as <- <-. eapply IH; [|exact prior|exact E]. split; [|intro; exact I].
    apply state_caps_bounded_init_callee. exact (proj1 caps).
Qed.

(* A callee gets its own loan vector. Calls, including failed and trapped
   calls, always return the caller's original vector. *)
Fixpoint keeps_loans code :=
  match code with
  | IRLoanAcquire _ | IRLoanRestore _ => false
  | IRSeq a b | IRBranch _ a b => keeps_loans a && keeps_loans b
  | IRFrame _ body | IRLoop _ _ body => keeps_loans body
  | _ => true
  end.

Lemma stable depth env code st r :
  keeps_loans code = true ->
  eval_stage0 depth env code st = Some r ->
  st_loans (res_state r) = st_loans st.
Proof.
  revert code st r. induction depth as [|n IH]; intros code st r ok E; [discriminate|].
  destruct code; cbn [keeps_loans] in ok; cbn [eval_stage0] in E; try discriminate.
  all: try solve [
    repeat match type of E with
    | context [eval_expr ?regs ?e] => destruct (eval_expr regs e)
    | context [st_regs ?s ?i] => destruct (st_regs s i)
    | context [st_slots ?s ?i] => destruct (st_slots s i) as [[] []]
    | context [eval_cap_op ?op ?c] => destruct (eval_cap_op op c)
    | context [(_ && _)%bool] => destruct (_ && _)%bool
    end;
    injection E as <-; reflexivity].
  - apply andb_true_iff in ok as [a b].
    destruct (eval_stage0 n env code1 st) as [first|] eqn:A; [|discriminate].
    pose proof (IH _ _ _ a A) as H.
    destruct first; [rewrite (IH _ _ _ b E); exact H|injection E as <-; exact H|injection E as <-; exact H].
  - apply andb_true_iff in ok as [a b].
    destruct (eval_expr _ _) as [v|]; [|injection E as <-; reflexivity].
    destruct (N.eqb v 0); [exact (IH _ _ _ b E)|exact (IH _ _ _ a E)].
  - destruct bound as [|bound]; [injection E as <-; reflexivity|].
    destruct (eval_expr _ _) as [v|]; [|injection E as <-; reflexivity].
    destruct (N.eqb v 0); [injection E as <-; reflexivity|].
    destruct (eval_stage0 n env code st) as [first|] eqn:A; [|discriminate].
    pose proof (IH _ _ _ ok A) as H.
    destruct first; [rewrite (IH (IRLoop bound cond code) _ _ ok E); exact H
                    |injection E as <-; exact H|injection E as <-; exact H].
  - destruct (eval_stage0 n env code _) as [first|] eqn:A; [|discriminate].
    pose proof (IH _ _ _ ok A) as H.
    destruct first; injection E as <-; exact H.
  - destruct (env callee) as [[kinds body] src].
    destruct (eval_stage0 n env body _) as [[]|]; try discriminate; injection E as <-; reflexivity.
Qed.


Definition framed code :=
  match code with IRFrame _ body => keeps_loans body | _ => false end.

(* A fresh frame hides even unrelated capabilities in the caller's slots.
   Count ambient registers in the entry authority inventory. *)
Theorem frame_trace depth env code st r seen roots :
  framed code = true ->
  (forall i, val_bounded_by_roots roots (st_regs st i)) ->
  traced depth env code st [] = Some (r, seen) ->
  st_slots (res_state r) = st_slots st /\
  st_loans (res_state r) = st_loans st /\
  (forall i, val_bounded_by_roots roots (st_regs (res_state r) i)) /\
  Forall (licensed roots) seen.
Proof.
  destruct depth as [|n]; [discriminate|].
  destruct code; try discriminate. cbn [traced framed].
  intros keeps regs.
  destruct (traced n env code (with_slots st (init_frame_slots slot_kinds)) [])
    as [[first log]|] eqn:A; [|discriminate].
  assert (caps : state_caps_bounded roots (with_slots st (init_frame_slots slot_kinds))).
  { split; [exact regs|intro; exact I]. }
  pose proof (outcome _ _ _ _ _ _ _ A) as E.
  pose proof (stable _ _ _ _ _ keeps E) as loans.
  pose proof (proj1 (stage0_capability_no_forgery _ _ _ _ _ _ caps E)) as after.
  pose proof (trace_authority _ _ _ _ _ _ _ _ caps (Forall_nil _) A) as events.
  intro R. injection R as <- <-. destruct first;
    exact (conj eq_refl (conj loans (conj after events))).
Qed.

Definition address origin (i : nat) := (origin + N.of_nat i)%N.
Definition in_range a := (a <? 2^36)%N.

(* A suspended owner cannot authorize a write. An uninitialized byte or
   a tagged overwrite cannot satisfy a read. Stage 0 has unbounded scalar
   cells, so the representation must also rule out over-wide stores. *)
Fixpoint record (origin : N) (owner : nat -> nat) (loans : nat -> bool)
                (initial : B.Stores) (log : list event) : option B.Stores :=
  match log with
  | [] => Some initial
  | e :: rest =>
    match record origin owner loans initial rest with
    | None => None
    | Some history =>
      match e with
      | Read i v =>
        let a := address origin i in
        match B.last_write history a with
        | Some byte =>
          if in_range a && (v <? 256)%N && N.eqb v byte then Some history else None
        | _ => None
        end
      | Write i v =>
        let a := address origin i in
        if in_range a && (v <? 256)%N && negb (loans (owner i))
        then Some ((a, Some v) :: history) else None
      end
    end
  end.

Definition stores_fit e :=
  match e with Read _ _ => True | Write _ v => (v < 256)%N end.

Definition ready roots origin (owner : nat -> nat) (loans : nat -> bool) :=
  forall w i, granted roots w i ->
    in_range (address origin i) = true /\ (w = true -> loans (owner i) = false).

Definition represents roots origin stores (m : nat -> N) :=
  forall i, (granted roots false i \/ granted roots true i) ->
    B.last_write stores (address origin i) = Some (m i) /\ (m i < 256)%N.

Definition preserved roots origin before after :=
  forall q, (forall i, granted roots true i -> q <> address origin i) ->
    B.last_write after q = B.last_write before q.

Definition allowed origin (owner : nat -> nat) (loans : nat -> bool) e :=
  match e with
  | Read i _ => in_range (address origin i) = true
  | Write i v => in_range (address origin i) = true /\ (v < 256)%N /\ loans (owner i) = false
  end.

Lemma checked_accesses origin owner loans stores log after :
  record origin owner loans stores log = Some after ->
  Forall (allowed origin owner loans) log.
Proof.
  revert after. induction log as [|e rest IH]; intros after E; [constructor|].
  cbn [record] in E.
  destruct (record origin owner loans stores rest) as [h|] eqn:R; [|discriminate].
  constructor; [|exact (IH h eq_refl)]. destruct e as [i v|i v]; cbn [allowed].
  - destruct (B.last_write _ _); [|discriminate].
    destruct (_ && _)%bool eqn:T; [|discriminate].
    repeat rewrite andb_true_iff in T. exact (proj1 (proj1 T)).
  - destruct (_ && _)%bool eqn:T; [|discriminate].
    repeat rewrite andb_true_iff in T. destruct T as [[limit octet] free].
    repeat split; [exact limit|now apply N.ltb_lt|now apply negb_true_iff].
Qed.

Theorem replay_history roots origin owner loans stores initial final log :
  represents roots origin stores initial ->
  Forall (licensed roots) log -> Forall (allowed origin owner loans) log ->
  replay initial log = Some final ->
  exists after,
    record origin owner loans stores log = Some after /\
    represents roots origin after final /\ preserved roots origin stores after.
Proof.
  intro init. revert final.
  induction log as [|e rest IH]; intros final rights fits E.
  - injection E as <-. exists stores. split; [reflexivity|]. split; [exact init|].
    intros q _. reflexivity.
  - apply Forall_cons_iff in rights as [grant tail].
    apply Forall_cons_iff in fits as [fit remaining].
    cbn [replay] in E. destruct (replay initial rest) as [m|] eqn:R; [|discriminate].
    destruct (IH m tail remaining eq_refl) as [h [history [valid frame]]].
    cbn [record]. rewrite history. destruct e as [i v|i v].
    + destruct (N.eqb (m i) v) eqn:read; [|discriminate]. injection E as <-.
      apply N.eqb_eq in read. subst v.
      destruct (valid i (or_introl grant)) as [last octet].
      rewrite last, fit, N.eqb_refl, (proj2 (N.ltb_lt _ _) octet).
      exists h. exact (conj eq_refl (conj valid frame)).
    + injection E as <-. destruct fit as [limit [octet free]].
      rewrite limit, (proj2 (N.ltb_lt _ _) octet), free.
      eexists. split; [reflexivity|]. split.
      * intros j live. cbn [B.last_write]. unfold upd_mem.
        destruct (Nat.eq_dec j i) as [->|different].
        -- rewrite Nat.eqb_refl, N.eqb_refl. exact (conj eq_refl octet).
        -- rewrite (proj2 (Nat.eqb_neq _ _) different).
           rewrite (proj2 (N.eqb_neq (address origin i) (address origin j)) ltac:(unfold address; lia)).
           exact (valid j live).
      * intros q disjoint. cbn [B.last_write].
        rewrite (proj2 (N.eqb_neq _ _) (not_eq_sym (disjoint i grant))).
        exact (frame q disjoint).
Qed.

(* On a represented initial window, replay refuses exactly when a
   touched address, stored value or owner flag violates the policy. *)
Theorem checked_execution depth env code st r seen roots origin owner stores :
  framed code = true ->
  (forall i, val_bounded_by_roots roots (st_regs st i)) ->
  represents roots origin stores (st_mem st) ->
  traced depth env code st [] = Some (r, seen) ->
  (Forall (allowed origin owner (st_loans st)) seen <->
   exists after,
     record origin owner (st_loans st) stores seen = Some after /\
     represents roots origin after (st_mem (res_state r)) /\ preserved roots origin stores after).
Proof.
  intros F regs init E. split.
  - intros policy. destruct (frame_trace _ _ _ _ _ _ _ F regs E) as [_ [_ [_ G]]].
    eapply replay_history; [exact init|exact G|exact policy|].
    eapply trace_memory; [|exact E]. reflexivity.
  - intros [after [R _]]. eapply checked_accesses. exact R.
Qed.

Theorem represented_execution depth env code st r seen roots origin owner stores :
  framed code = true ->
  (forall i, val_bounded_by_roots roots (st_regs st i)) ->
  ready roots origin owner (st_loans st) ->
  represents roots origin stores (st_mem st) ->
  traced depth env code st [] = Some (r, seen) ->
  Forall stores_fit seen ->
  st_slots (res_state r) = st_slots st /\
  st_loans (res_state r) = st_loans st /\
  (forall i, val_bounded_by_roots roots (st_regs (res_state r) i)) /\
  Forall (licensed roots) seen /\
  exists after,
    record origin owner (st_loans st) stores seen = Some after /\
    represents roots origin after (st_mem (res_state r)) /\ preserved roots origin stores after.
Proof.
  intros F regs safe init E octets.
  destruct (frame_trace _ _ _ _ _ _ _ F regs E) as [S [L [A G]]].
  split; [exact S|]. split; [exact L|]. split; [exact A|]. split; [exact G|].
  apply (proj1 (checked_execution _ _ _ _ _ _ _ _ owner _ F regs init E)).
  rewrite Forall_forall in G, octets |- *. intros e I.
  specialize (G e I). specialize (octets e I). destruct e as [i v|i v].
  - exact (proj1 (safe false i G)).
  - destruct (safe true i G) as [limit free].
    exact (conj limit (conj octets (free eq_refl))).
Qed.

(* A caller places two initialized spans next to one another. Loan one
   protects the input, loan zero protects the output when requested.
   Caller slots deliberately contain a capability outside these spans. *)
Definition sample env code (dst src : list N) off count block :=
  let bytes := dst ++ src in
  let p := length dst in
  let extent := length bytes in
  let span b n wr := VCap (mkCapVal true b n b true wr) in
  let regs i := nth i [span 0 p true; span p (length src) false; VInt off; VInt count] (VInt 0) in
  let m i := nth i bytes 0%N in
  let owner i := if i <? p then 0 else 1 in
  let loans i := if i =? 0 then block else true in
  let st := mkState m regs (fun _ => (SlotCap, span extent 1 true)) loans in
  let places := seq 0 extent in
  let history := map (fun i => (address 4096 i, Some (m i))) places in
  match traced 48 env code st [] with
  | Some (r, log) =>
    let status := match r with
                  | ResOk _ => (0, 0%N)
                  | ResErrExit _ n => (1, n)
                  | ResTrap _ n => (2, n)
                  end in
    match record 4096 owner loans history log with
    | Some after =>
      Some (status, length log, map (fun i => B.last_write after (address 4096 i)) places)
    | _ => None
    end
  | None => None
  end.

Definition trial := [Read 1 21; Write 1 21; Read 1 9].
Definition old : B.Stores := [(101%N, Some 9%N)].

Example history_controls :
  let check := record 100 (fun i => i) (fun _ => false) in
  check old trial = Some ((101%N, Some 21%N) :: old) /\
  check ((101%N, None) :: old) trial = None /\
  check old [Read 1 9; Write 1 21] = None /\
  check old [Write 1 256] = None /\
  record 100 (fun i => i) (fun id => Nat.eqb id 1) old trial = None /\
  record 68719476735 (fun i => i) (fun _ => false) old [Write 1 1] = None /\
  framed (IRFrame [] (IRSeq (IRLoanAcquire 1) (IRFailExit 5))) = false.
Proof. vm_compute. repeat split. Qed.

End StageAuthority.
