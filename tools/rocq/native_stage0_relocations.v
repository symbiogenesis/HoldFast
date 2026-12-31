(* SPDX-License-Identifier: Apache-2.0 *)
(* A development layout for the two projected programs. One 32 KiB
   reservation per function, one 1 KiB slot per selected call. *)
From Stdlib Require Import Strings.String Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_projection native_stage0_delivery
  native_stage0_reuse native_stage0_link native_stage0_activation native_stage0_bank
  packet_steps.
Import NativeStage0IR ListNotations StageLink.
Local Open Scope N_scope.

Module StageRelocations.

Definition entry (i : nat) := F.base + 65536 + 32768 * N.of_nat i.
Definition site (i j : nat) := entry i + 1024 * N.of_nat j + 512.
Definition transfer := (string * nat * nat * string * N * N)%type.

Definition request (symbols names : list string) (caller : string) (i j id : nat) :=
  match nth_error symbols id with
  | Some name =>
    match StageProjection.position name names with
    | Some k => if (j <? 32)%nat then Some (caller,j,id,name,site i j,entry k) else None
    | None => None
    end
  | None => None
  end.

Definition directory symbols env (rows : list (string * IRStmt)) :=
  flat_map (fun '(i,(name,code)) =>
    let calls := StageReuse.sites (StageDelivery.output env code) in
    map (fun '(j,(id,_,_)) => request symbols (map fst rows) name i j id)
      (combine (seq 0 (length calls)) calls))
    (combine (seq 0 (length rows)) rows).

Definition checked (row : transfer * N) :=
  let '((_,_,_,_,addr,dest),w) := row in direct addr dest w.

Definition binding env (rows : list (string * IRStmt)) (row : transfer * N) :=
  let '((_,_,id,name,_,dest),_) := row in
  match StageProjection.position name (map fst rows) with
  | None => False
  | Some k =>
    match nth_error rows k with
    | Some (label,code) =>
      label = name /\ dest = entry k /\
      StageDelivery.target env id = ([],StageDelivery.output env code,StageProjection.result_register name)
    | None => False
    end
  end.

Fixpoint bindings env rows table :=
  match table with [] => True | row :: tail => binding env rows row /\ bindings env rows tail end.

Lemma bound env rows table : bindings env rows table -> Forall (binding env rows) table.
Proof. induction table; cbn [bindings]; intuition. Qed.

Definition accepts symbols env rows table :=
  directory symbols env rows = map (fun row => Some (fst row)) table /\
  forallb checked table = true /\ bindings env rows table.

Theorem resolved symbols env rows table caller j id name addr dest :
  accepts symbols env rows table ->
  In (Some (caller,j,id,name,addr,dest)) (directory symbols env rows) ->
  exists w, In ((caller,j,id,name,addr,dest),w) table /\
    direct addr dest w = true /\
    forall text s, P.pc s = addr -> P.stopped s = false -> P.fetch text addr = Some w ->
      exists e, P.Steps text s [P.retired addr w e] (enter s dest).
Proof.
  intros [all [valid _]] member. rewrite all,in_map_iff in member.
  destruct member as [[x w] [same hit]]. injection same as eq. cbn [fst] in eq. subst x.
  rewrite forallb_forall in valid. specialize (valid _ hit).
  exists w. split; [assumption|]. split; [exact valid|].
  intros text s pc live fetched. rewrite <- pc in fetched,valid |- *.
  exact (invoke _ _ _ _ live fetched valid).
Qed.

Lemma ordinal {X : Type} (rows : list X) i x :
  nth_error rows i = Some x -> In (i,x) (combine (seq 0 (length rows)) rows).
Proof.
  assert (general : forall start, nth_error rows i = Some x ->
     In ((start+i)%nat,x) (combine (seq start (length rows)) rows)).
  { revert i. induction rows as [|y ys ih]; intros [|j] start hit; try discriminate.
    - injection hit as ->. left. now rewrite Nat.add_0_r.
    - right. replace (start + S j)%nat with (S start+j)%nat by lia. now apply ih. }
  exact (general O).
Qed.

(* Select by ordinal, including repeated calls to the same function and
   calls in untaken branches. The target is the actual lowered dispatch body. *)
Theorem coverage symbols env rows table i caller code j id args dst :
  accepts symbols env rows table ->
  nth_error rows i = Some (caller,code) ->
  nth_error (StageReuse.sites (StageDelivery.output env code)) j = Some (id,args,dst) ->
  exists name k callee w, (j < 32)%nat /\ nth_error symbols id = Some name /\
    nth_error rows k = Some (name,callee) /\
    StageDelivery.target env id = ([],StageDelivery.output env callee,StageProjection.result_register name) /\
    In ((caller,j,id,name,site i j,entry k),w) table /\
    direct (site i j) (entry k) w = true.
Proof.
  intros accepted caller_row selected.
  assert (hit : In (request symbols (map fst rows) caller i j id) (directory symbols env rows)).
  { unfold directory. apply in_flat_map. exists (i,(caller,code)). split; [now apply ordinal|].
    apply in_map_iff. exists (j,(id,args,dst)). split; [reflexivity|now apply ordinal]. }
  assert (defined : request symbols (map fst rows) caller i j id <> None).
  { rewrite (proj1 accepted),in_map_iff in hit.
    destruct hit as [x [<- _]]. discriminate. }
  unfold request in defined,hit. destruct (nth_error symbols id) as [name|] eqn:label; [|contradiction].
  destruct (StageProjection.position name (map fst rows)) as [k|] eqn:found; [|contradiction].
  destruct (j <? 32)%nat eqn:small; [|contradiction]. apply Nat.ltb_lt in small.
  destruct (resolved _ _ _ _ _ _ _ _ _ _ accepted hit) as [w [member [call _]]].
  destruct accepted as [_ [_ pairs]]. apply bound in pairs. rewrite Forall_forall in pairs. specialize (pairs _ member).
  cbn [binding] in pairs. rewrite found in pairs. destruct (nth_error rows k) as [[n body]|] eqn:row;
    [|contradiction]. destruct pairs as [-> [_ exact_body]].
  exists name,k,body,w. repeat split; assumption.
Qed.

Theorem distinct i j k l :
  (j < 32)%nat -> (l < 32)%nat ->
  site i j = site k l -> i = k /\ j = l.
Proof. unfold site,entry. lia. Qed.

Theorem fits i j caller child :
  (j < 32)%nat -> (child <= 82)%nat ->
  entry i <= site i j - 4 * N.of_nat (StageActivation.enter caller child) /\
  site i j + 4 + 4 * (N.of_nat (StageActivation.leave caller child) + 2) < entry (S i) /\
  4 * N.of_nat (StageActivation.enter caller child) < 512 /\
  4 + 4 * (N.of_nat (StageActivation.leave caller child) + 2) < 512.
Proof.
  unfold site,entry,StageActivation.enter,StageActivation.leave,StageBank.window.
  rewrite Nat2N.inj_succ. lia.
Qed.

Example controls :
  let pc := site 0 0 in
  direct pc (entry 1) 0x601070ef = true /\
  direct pc (entry 2) 0x601070ef = false /\
  direct pc (entry 1) 0x6010706f = false /\
  direct pc (entry 1) 0x1601070ef = false /\
  direct (site 1 0) (entry 0) 0xe01f70ef = true /\
  request ["f"%string] ["f"%string] "f"%string 0 32 0 = None /\
  request ["f"%string] [] "f"%string 0 0 0 = None.
Proof. vm_compute. repeat split. Qed.

End StageRelocations.
