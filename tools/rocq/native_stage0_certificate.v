(* SPDX-License-Identifier: Apache-2.0 *)
(* Bind the [register machine](native_stage0_machine.v#start) to the
   [annotated exports](native_stage0_erasure.v#load_before) at their
   checked depths. Each entry has its own total private storage bound. *)
From Stdlib Require Import Strings.String Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_trace native_stage0_guard native_stage0_frames
  native_stage0_authority native_stage0_entry native_stage0_export native_stage0_erasure
  native_stage0_pipeline native_stage0_delivery native_stage0_fault native_stage0_layout
  native_stage0_stack native_stage0_bank native_stage0_machine native_stage0_realization.
Import NativeStage0IR StageTrace StageDelivery StageBank StageMachine StageRealization ListNotations.
Local Open Scope nat_scope.

Module StageCertificate.
Section Allocation.
Context (compact : bool).

Definition plan env code :=
  let lowered := output env code in
  let n := count compact lowered in
  option_map (fun extra => (n, overflow n + extra)) (peak compact 256 (target env) n lowered).

Definition execute env d p code st n room :=
  start compact p d (target env) n room (output env code) st.

Local Opaque StagePipeline.emit StagePipeline.dispatch StageStack.ready peak.

Theorem execution env d p code st n limit room :
  check env d code = true -> plan env code = Some (n,limit) -> limit <= room ->
  outcome compact [] n (StageGuard.run p d env code st []) (execute env d p code st n room).
Proof.
  unfold check,plan. rewrite !andb_true_iff. intros [[[[both ready] _] _] _].
  rewrite (StagePipeline.guarded_at _ _ d d p st both).
  destruct (peak _ _ _ _ _) as [extra|] eqn:P; [|discriminate].
  cbn [option_map]. injection 1 as <- <-. intro H.
  unfold execute,start. rewrite (proj2 (Nat.leb_le (overflow (count compact (output env code))) room) ltac:(lia)).
  eapply simulation; [exact ready|unfold output; rewrite counted; lia|exact P|lia|].
  repeat split.
  - intros i C. cbn [enter regs]. rewrite encoded, (proj2 (Nat.ltb_lt _ _) C), inverse. reflexivity.
  - intros i k E. now destruct i.
Qed.

Definition invoke env d code origin history args ranges n room :=
  if StageEntry.check origin history args then
    execute env d (StageGuard.byte_policy origin (fun a => a) (StageEntry.held ranges))
      code (StageEntry.initial origin history args ranges (init_frame_slots [])) n room
  else None.

Lemma call env d code origin history args ranges n limit room :
  check env d code = true -> plan env code = Some (n,limit) -> limit <= room ->
  outcome compact [] n
    (StageEntry.invoke origin history args ranges (init_frame_slots []) d (target env) (output env code))
    (invoke env d code origin history args ranges n room).
Proof.
  intros H P B. rewrite <- (StageDelivery.invoke _ _ _ _ _ _ _ _ H).
  pose proof H as F. unfold check, StagePipeline.both, StagePipeline.check in F.
  rewrite !andb_true_iff in F. destruct F as [[[[[[[[[[F _] _] _] _] _] _] _] _] _] _].
  unfold StageEntry.invoke, invoke, StageGuard.execute. rewrite F,andb_true_r.
  destruct (StageEntry.check _ _ _); [eapply execution; eassumption|exact I].
Qed.

Theorem publication env d code origin history args ranges n limit room tag s seen :
  check env d code = true -> plan env code = Some (n,limit) -> limit <= room ->
  invoke env d code origin history args ranges n room = Some (tag,s,seen) ->
  loans s = StageEntry.held ranges /\
  (forall i, place compact i < n -> val_bounded_by_roots (StageEntry.roots args) (read compact n s i)) /\
  Forall (StageAuthority.licensed (StageEntry.roots args)) seen /\
  exists after,
    StageAuthority.record origin (fun a => a) (StageEntry.held ranges) history seen = Some after /\
    StageAuthority.represents (StageEntry.roots args) origin after (memory s) /\
    StageAuthority.preserved (StageEntry.roots args) origin history after /\
    forall base len i, In (base,len) ranges -> base <= i < base + len ->
      StageAuthority.B.last_write after (StageAuthority.address origin i) =
      StageAuthority.B.last_write history (StageAuthority.address origin i).
Proof.
  intros H P B R.
  pose proof (call env d code origin history args ranges n limit room H P B) as A.
  rewrite R in A. destruct (StageEntry.invoke _ _ _ _ _ _ _ _) as [[r log]|] eqn:J; [|contradiction].
  destruct A as [-> [[M [L [G _]]] _]].
  destruct (StageDelivery.publication _ _ _ _ _ _ _ _ _ _ H J) as [_ [_ [held [roots [events memory_ok]]]]].
  rewrite <- L. split; [exact held|]. split.
  - intros i C. rewrite <- (lookup compact n _ s _ G C). apply roots.
  - rewrite <- M. auto.
Qed.

Theorem refusal env d code origin history args ranges n limit room :
  check env d code = true -> plan env code = Some (n,limit) -> limit <= room ->
  let st := StageEntry.initial origin history args ranges (init_frame_slots []) in
  let p := StageGuard.byte_policy origin (fun a => a) (StageEntry.held ranges) in
  invoke env d code origin history args ranges n room = None <->
  StageEntry.check origin history args = false \/
  (StageEntry.check origin history args = true /\
    exists r seen prior key,
      traced d env code st [] = Some (r,seen) /\ StageFault.first p seen = Some (prior,key)).
Proof.
  intros H P B. cbn zeta.
  pose proof (call env d code origin history args ranges n limit room H P B) as A.
  rewrite <- (StageFault.no_publication env d code origin history args ranges (init_frame_slots []) H).
  destruct (StageEntry.invoke _ _ _ _ _ _ _ _) as [[r log]|],
           (invoke _ _ _ _ _ _ _ _ _) as [[[tag s] seen]|]; try contradiction; intuition discriminate.
Qed.

Theorem exports env d annotated erased sites client path digest capacity rows name p st code n room :
  StageErasure.matches annotated erased sites ->
  StageExport.load erased client path digest capacity = Some rows ->
  forallb (fun row => check env d (snd row)) rows = true ->
  find (fun row => String.eqb (fst row) name) rows = Some (name,code) ->
  plan env code = Some (n,room) ->
  outcome compact [] n
    (StageErasure.observe (StageErasure.load_before annotated client path digest capacity) name p d env st)
    (execute env d p code st n room).
Proof.
  intros E L checks found P.
  rewrite (StageErasure.projection _ _ _ _ _ _ _ E), L.
  unfold StageErasure.observe. rewrite found. apply find_some in found as [member _].
  rewrite forallb_forall in checks. apply (execution _ _ _ _ _ _ room); [exact (checks _ member)|exact P|lia].
Qed.

End Allocation.
Definition combine (before after : option (nat * nat)) :=
  match before,after with
  | Some (n,x),Some (m,y) =>
    if (m <=? n) && (y <=? x) then Some ((n,x),(m,y)) else None
  | _,_ => None
  end.

Definition table (before after : IRStmt -> option (nat * nat)) (rows : list (string * IRStmt)) :=
  map (fun '(name,code) => (name,combine (before code) (after code))) rows.
Definition report env := table (plan false env) (plan true env).

Lemma unpacked before after (P : option (nat * nat * (nat * nat)) -> Prop) :
  combine before after <> None -> P (combine before after) ->
  exists n x m y, P (Some ((n,x),(m,y))) /\
    m <= n /\ y <= x /\ before = Some (n,x) /\ after = Some (m,y).
Proof.
  destruct before as [[n x]|], after as [[m y]|]; cbn [combine]; try contradiction.
  destruct (_ && _)%bool eqn:test; [|contradiction].
  apply andb_true_iff in test as [U V]. apply Nat.leb_le in U,V.
  intros _ H. exists n,x,m,y. auto.
Qed.

Lemma row before after rows name code :
  Forall (fun entry => snd entry <> None) (table before after rows) ->
  find (fun entry => String.eqb (fst entry) name) rows = Some (name,code) ->
  exists n x m y,
    In (name,Some ((n,x),(m,y))) (table before after rows) /\
    m <= n /\ y <= x /\ before code = Some (n,x) /\ after code = Some (m,y).
Proof.
  intros F found.
  apply (unpacked (before code) (after code) (fun item => In (name,item) (table before after rows))).
  all: assert (member : In (name,combine (before code) (after code)) (table before after rows))
    by (apply in_map_iff; exists (name,code); split; [reflexivity|now apply find_some in found]).
  - rewrite Forall_forall in F. exact (F _ member).
  - exact member.
Qed.

Definition matched env d name code rows p st source :=
  exists n x m y,
    In (name,Some ((n,x),(m,y))) (report env rows) /\
    m <= n /\ y <= x /\
    plan false env code = Some (n,x) /\ plan true env code = Some (m,y) /\
    outcome false [] n source (execute false env d p code st n x) /\
    outcome true [] m source (execute true env d p code st m y).

Theorem coverage env d annotated erased sites client path digest capacity rows name code p st :
  StageErasure.matches annotated erased sites ->
  StageExport.load erased client path digest capacity = Some rows ->
  forallb (fun row => check env d (snd row)) rows = true ->
  Forall (fun row => snd row <> None) (report env rows) ->
  find (fun row => String.eqb (fst row) name) rows = Some (name,code) ->
  matched env d name code rows p st
    (StageErasure.observe (StageErasure.load_before annotated client path digest capacity) name p d env st).
Proof.
  intros E L C F found.
  destruct (row (plan false env) (plan true env) rows name code F found)
    as [n [x [m [y [found_plan [U [V [A B]]]]]]]].
  exists n,x,m,y. exact (conj found_plan (conj U (conj V (conj A (conj B
    (conj (exports false env d annotated erased sites client path digest capacity rows name p st code n x
      E L C found A)
      (exports true env d annotated erased sites client path digest capacity rows name p st code m y
      E L C found B))))))).
Qed.

(* Cross a call with a tagged argument in the last hardware register and
   its copy in overflow. The inner frame spills and reloads the argument.
   Both failure paths unwind, while a one-byte shortage refuses execution. *)
Example controls :
  let cap := VCap (mkCapVal true 2 3 2 true false) in
  let st := mkState (fun _ => 7%N) (fun i => if i =? 23 then cap else VInt 0)
    (init_frame_slots []) (fun _ => false) in
  let env : FuncEnv := fun f =>
    let body := match f with
      | 0 => IRSeq (IRSpillCap 0 0) (IRReloadCap 1 0)
      | 1 => IRFailExit 5
      | _ => IRWrite 0 (EConst 0) (EConst 3)
      end in ([],IRFrame [SlotCap;SlotCap] body,1) in
  let code f := IRSeq (IRCap 24 23 CapMove) (IRCall f [24] 80) in
  let probe f room := option_map
    (fun '(tag,t,log) => (tag,read true 45 t 23,read true 45 t 24,read true 45 t 80,log))
    (start true StageFault.unrestricted 8 env 45 room (code f) st) in
  peak true 8 env 45 (code 0) = Some 400 /\
  probe 0 736 = Some (Done,cap,cap,cap,[]) /\
  probe 0 735 = None /\
  probe 1 736 = Some (Done,cap,cap,VInt 5,[]) /\
  probe 2 736 = Some (Fault 3,cap,cap,VInt 0,[]) /\
  let costs compact := plan compact env (IRFrame [] (IRValAssign 44 (EConst 1))) in
  combine (costs false) (costs true) = None /\
  read true 81 (write true (write true (enter true 81 st) 80 cap) 44 (VInt 3)) 80 = cap.
Proof. vm_compute. repeat split. Qed.

End StageCertificate.
