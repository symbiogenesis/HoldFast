(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Lia.
Require Import packet_steps packet_execution packet_callback packet_callback_privacy
  packet_registers packet_scrub packet_callback_order packet_roundtrip packet_startup
  packet_schedule.
Import ListNotations.

(* Execute one fetched instruction per retirement. Retain the continuation
   at every cut, including inside a switch. A fault is distinct from a
   completed phase. No transcript provides a PC, operand or effect. *)
Module PacketProgress.
Import PacketSteps PacketExecution PacketCallbackOrder PacketRoundtrip.
Module Sched := PacketSchedule.

Inductive Execution (A : Type) :=
| Fault
| Return (value : A)
| Retire (sample : Sample) (next : unit -> Execution A).
Arguments Fault {A}.
Arguments Return {A} _.
Arguments Retire {A} _ _.

Section MachineCode.
Context {A : Type}.

Fixpoint issue (step : Machine -> N -> Result) text n s (k : Machine -> Execution A) :=
  match n with
  | O => k s
  | S remaining =>
      if stopped s then Fault else
      match fetch text (pc s) with
      | None => Fault
      | Some w =>
          match step s w with
          | None => Fault
          | Some (effects,t) =>
              Retire (retired (pc s) w effects) (fun _ => issue step text remaining t k)
          end
      end
  end.

Definition block code s := issue execute code (length code) (V.armed s).

(* The public check authorizes the callbacks before dispatch. Only their
   register inputs, programs and lengths are needed here. *)
Definition switch s c (k : Machine -> Execution A) :=
  block (Sched.save s) s (fun t =>
    issue K.step (program c) (length (observations c)) (P.startup t (registers c)) (fun u =>
      block (Sched.load s) u (fun v =>
        block PacketScrub.code v (fun w => k (V.resume s w))))).

Fixpoint phase text (plan : Sched.Plan) n s (k : Machine -> Execution A) :=
  match plan with
  | [] => issue execute text n s k
  | (gap,c)::rest =>
      if gap <=? n then
        issue execute text gap s (fun a => switch a c (fun b => phase text rest (n-gap) b k))
      else Fault
  end.

Inductive Prefix : Execution A -> list Sample -> Execution A -> Prop :=
| Pause state : Prefix state [] state
| Step row next rows after :
    Prefix (next tt) rows after -> Prefix (Retire row next) (row::rows) after.

Lemma append start first middle last finish :
  Prefix start first middle -> Prefix middle last finish ->
  Prefix start (first ++ last) finish.
Proof. induction 1; simpl; auto using Step. Qed.

Lemma linked text s log t :
  Steps text s log t -> forall k,
  Prefix (issue execute text (length log) s k) log (k t).
Proof.
  induction 1 as [s|s w changes t tail u active fetched ran _ ih]; intros k; [constructor|].
  cbn [length issue]. rewrite active, fetched, ran. now apply Step.
Qed.

Lemma callback text s log t :
  K.Trace text s log t -> forall k,
  Prefix (issue K.step text (length log) s k) log (k t).
Proof.
  induction 1 as [s|s w changes t tail u active fetched ran _ ih]; intros k; [constructor|].
  cbn [length issue]. rewrite active, fetched, ran. now apply Step.
Qed.

Lemma straight code s log t :
  Sched.block code s log t -> forall k, Prefix (block code s k) log (k t).
Proof.
  intros actual k. unfold block. rewrite <- (Sched.size _ _ _ _ actual).
  now apply linked, actual.
Qed.

Theorem switched s c log t :
  Sched.Switch s c log t -> forall k, Prefix (switch s c k) log (k t).
Proof.
  intros [a b v w first second third saved [_ invoked] loaded cleared] k.
  unfold switch. eapply append; [exact (straight _ _ _ _ saved _)|].
  eapply append; [exact (callback _ _ _ _ invoked _)|].
  eapply append; [exact (straight _ _ _ _ loaded _)|].
  exact (straight _ _ _ _ cleared _).
Qed.

Theorem replay text plan :
  forall s rows log t, Sched.visit text plan s rows log t ->
  forall k, Prefix (phase text plan (length rows) s k) log (k t).
Proof.
  induction plan as [|[gap c] rest ih]; intros s rows log t actual k.
  - destruct actual as [ran ->]. now apply linked.
  - destruct actual as [bound [a [b [turn [suffix [front [call [later ->]]]]]]]].
    cbn [phase]. rewrite (proj2 (Nat.leb_le _ _) bound).
    pose proof (linked _ _ _ _ front) as path.
    rewrite length_firstn, Nat.min_l in path by assumption.
    eapply append; [exact (path _)|]. eapply append; [exact (switched _ _ _ _ call _)|].
    now rewrite <- length_skipn; apply ih.
Qed.

(* A complete run fixes all possible prefixes, even if the stop point
   was chosen adaptively. Conversely every cut through the last
   retirement can be reached. *)
Definition completes state log value := Prefix state log (Return value).

Lemma continuation start log value :
  completes start log value ->
  forall seen current, Prefix start seen current ->
  exists rest, log = seen ++ rest /\ completes current rest value.
Proof.
  intros all seen current prefix. unfold completes in *.
  revert log value all. induction prefix as [s|row next rows after path ih];
    intros log value full.
  - now exists log.
  - inversion full; subst.
    match goal with
    | suffix : Prefix (next tt) _ (Return _) |- _ =>
        destruct (ih _ _ suffix) as [rest [-> done]]; now exists rest
    end.
Qed.

Lemma cut start log value :
  completes start log value ->
  forall n, n <= length log ->
  exists current, Prefix start (firstn n log) current /\ completes current (skipn n log) value.
Proof.
  intros all n. revert start log all.
  induction n as [|n ih]; intros start log all room.
  - exists start. split; [constructor|assumption].
  - destruct log as [|head rest]; [inversion room|].
    unfold completes in all. inversion all; subst.
    match goal with
    | tail : Prefix _ rest (Return _) |- _ =>
        destruct (ih _ _ tail ltac:(simpl in room; lia)) as [u [prefix done]];
        exists u; split; [now constructor|exact done]
    end.
Qed.

Definition guaranteed state log value :=
  (forall n, n <= length log ->
     exists current, Prefix state (firstn n log) current /\
       completes current (skipn n log) value) /\
  (forall seen current, Prefix state seen current ->
     seen = firstn (length seen) log /\ length seen <= length log /\
     completes current (skipn (length seen) log) value /\
     (current = Return value /\ seen = log \/
      exists row next, current = Retire row next /\ length seen < length log)).

Theorem progress state log value :
  completes state log value -> guaranteed state log value.
Proof.
  intro full. split; [now apply cut|]. intros seen current prefix.
  destruct (continuation _ _ _ full _ _ prefix) as [rest [-> more]].
  rewrite firstn_app, skipn_app, Nat.sub_diag, firstn_all, skipn_all, app_nil_r, length_app.
  split; [reflexivity|]. split; [lia|]. split; [exact more|].
  unfold completes in more. inversion more; subst.
  - left. now rewrite app_nil_r.
  - right. do 2 eexists. split; [reflexivity|simpl; lia].
Qed.

End MachineCode.

Definition entered text n m early late s : Execution (Machine * Machine) :=
  phase text early n s (fun u => phase text late m u (fun v => Return (u,v))).

Theorem across text s n m early late front back log u v :
  Sched.phases text s n m early late front back log u v ->
  completes (entered text n m early late s) log (u,v).
Proof.
  intros [<- [<- [first [last [a [b ->]]]]]]. unfold completes, entered.
  eapply append; [exact (replay _ _ _ _ _ _ a _)|exact (replay _ _ _ _ _ _ b _)].
Qed.

(* Retain the metadata state as well as the reply. The bound and the
   prefix property concern the full, interleaved retirement stream. *)
Definition served reader code execute i log a m es :=
  exists p dst pkt,
    agrees i true log a m es p /\ U.crossed i a true p /\
    M.prepare a m = Some (dst,pkt) /\
    forall prior old saved, (forall r, (2 <= r <= 30)%N -> valid (prior r) = true) ->
    let s := D.previous prior old saved in
    let n := length (prefix p ++ checks p) in let h := length (body p) in
    forall early late x y, P.external s x -> Sched.both x n h early late = Some y ->
      exists all u v,
        length all = n + h + Sched.work early + Sched.work late /\
        guaranteed (entered (F.linked i) n h early late s) all (u,v) /\
        U.metadata i a m dst pkt u /\ J.held p u /\
        Sched.delivered_to reader code execute i a m p dst pkt v /\
        Sched.clean (early ++ late) s v /\ P.external v y.

Theorem validator reader code execute i log a m es :
  Sched.joined reader code execute i log a m es ->
  served reader code execute i log a m es.
Proof.
  intros [p [dst [pkt [match_p [guard [prep all]]]]]].
  exists p,dst,pkt. split; [exact match_p|]. split; [exact guard|]. split; [exact prep|].
  intros prior old saved ok s n h early late x y outside checked.
  destruct (all prior old saved ok early late x outside) as [some every].
  destruct (proj1 some (ex_intro _ y checked)) as [front [back [rows [u [v path]]]]].
  destruct (every _ _ _ _ _ path) as [_ [_ [[meta args] [post [used [clean [z [also last]]]]]]]].
  change (Sched.both x n h early late = Some z) in also. rewrite checked in also. injection also as <-.
  exists rows,u,v. split; [exact used|]. split; [apply progress; eapply across; exact path|].
  exact (conj meta (conj args (conj post (conj clean last)))).
Qed.

Definition rejected i log a m :=
  exists p, agrees i false log a m [] p /\ body p = [] /\ transfers (checks p) = [] /\
    forall prior old saved, (forall r, (2 <= r <= 30)%N -> valid (prior r) = true) ->
    let s := D.previous prior old saved in
    let n := length (prefix p ++ checks p) in
    forall plan x y, P.external s x -> Sched.check n x plan = Some y ->
      exists all v,
        length all = n + Sched.work plan /\
        guaranteed (phase (F.linked i) plan n s (@Return Machine)) all v /\
        pc v = F.resume i /\ bank v 10%N = C.Scalar 1 /\
        returns v = tl (returns (entry p)) /\ Sched.clean plan s v /\ P.external v y.

Theorem refusal i log a m : Sched.denied i log a m -> rejected i log a m.
Proof.
  intros [p [match_p [empty [quiet all]]]]. exists p.
  split; [exact match_p|]. split; [exact empty|]. split; [exact quiet|].
  intros prior old saved ok s n plan x y outside checked.
  destruct (Sched.decision _ _ _ _ (all prior old saved ok) plan x outside) as [some every].
  destruct (proj1 some (ex_intro _ y checked)) as [seen [rows [v [len path]]]].
  destruct (every _ _ _ len path) as [-> [used [clean [[done [status stack]] [z [also last]]]]]].
  change (Sched.check n x plan = Some z) in also. rewrite checked in also. injection also as <-.
  exists rows,v. split; [exact used|]. split; [apply progress; exact (replay _ _ _ _ _ _ path (@Return Machine))|].
  exact (conj done (conj status (conj stack (conj clean last)))).
Qed.

End PacketProgress.
