(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
Require Import packet_steps packet_execution packet_residue packet_registers packet_interruption
  packet_schedule packet_frame_bound packet_frame_integrity packet_control packet_resumed_control.
Import ListNotations.

(* Test the [frame plan](packet_frame_bound.v#phase) against the physical
   state at every linked instruction. A reservation is charged throughout
   setup and teardown, but only allocated bytes may be accessed. *)
Module PacketPhysicalStack.
Import PacketSteps PacketExecution.
Module R := PacketFrameBound.
Module D := PacketResidue.
Module I := PacketInterruption.
Module S := PacketSchedule.
Local Open Scope N_scope.

Definition pointer pos := C.Data C.stack pos C.top 254.
Definition depth rs (pcs : list N) :=
  R.reserved rs (map (fun p => (p,None)) pcs).

Definition allocated rs p rest :=
  match R.phase (R.owner rs p) p with
  | R.CopyOld | R.Reserve | R.Exit => depth rs rest
  | _ => depth rs (p :: rest)
  end.

Lemma within rs p rest : allocated rs p rest <= depth rs (p :: rest).
Proof.
  unfold allocated, depth. cbn [map R.reserved fst].
  destruct (R.phase _ _); lia.
Qed.

(* A required tagged capability is either live in a register or available
   as a complete, aligned eight-byte spill. Compare the expected authority
   itself as well as its encoding. *)
Inductive Home :=
| Reg (r : N) (v : C.Value)
| Slot (q : N) (v : C.Value).

Definition link r base back := Slot (base + PacketFrameIntegrity.link r) (C.Link back).

Definition saved_pointer r base top :=
  match R.role r with R.Compiled => [Slot base (pointer top)] | _ => [] end.

Definition saved r base top back := link r base back :: saved_pointer r base top.

Fixpoint suspended rs rest :=
  match rest with
  | [] => []
  | p :: tail =>
      let r := R.owner rs p in
      let here := match R.role r with
        | R.Harness => []
        | _ => saved r (C.top - depth rs rest) (C.top - depth rs tail) (hd 0 tail)
        end in
      here ++ suspended rs tail
  end.

(* The guard is frameless, with the caller's continuation in c1. Before
   the first call the harness still has to construct the stack root. *)
Definition active rs p rest :=
  let r := R.owner rs p in
  let base := C.top - depth rs (p :: rest) in
  let top := C.top - depth rs rest in
  let back := hd 0 rest in
  let live := Reg 1 (C.Link back) in
  match R.role r with
  | R.Harness => match rest with [] => [] | _ => [live] end
  | _ =>
    match R.phase r p with
    | R.CopyOld | R.Exit => [live]
    | R.Reserve | R.SaveOld =>
        match R.role r with R.Compiled => [live; Reg 30 (pointer top)] | _ => [live] end
    | R.Push | R.Restore => live :: saved_pointer r base top
    | R.Work | R.Pop => saved r base top back
    end
  end.

Definition required rs p rest :=
  match rest with
  | [] => []
  | _ => Reg 2 (pointer (C.top - allocated rs p rest)) ::
           active rs p rest ++ suspended rs rest
  end.

Definition backed s low home :=
  match home with
  | Reg r v => r < 32 /\ valid v = true /\ tag v = 1 /\ bank s r = v
  | Slot q v =>
      low <= q /\ q + 8 <= C.top /\ q mod 8 = 0 /\
      valid v = true /\ tag v = 1 /\ tags s (q/8) = v /\
      B.little_endian (memory s) q 8 = Some (packed v)
  end.

Definition same_value (x y : C.Value) : {x = y} + {x <> y}.
Proof. repeat decide equality. Defined.

Definition matches_cap x v :=
  valid v && (tag v =? 1) && (if same_value x v then true else false).

Definition available s low home :=
  match home with
  | Reg r v => (r <? 32) && matches_cap (bank s r) v
  | Slot q v =>
      (low <=? q) && (q + 8 <=? C.top) && (q mod 8 =? 0) && matches_cap (tags s (q/8)) v &&
      match B.little_endian (memory s) q 8 with
      | Some bits => bits =? packed v
      | None => false
      end
  end.

Lemma verified s low h : available s low h = true -> backed s low h.
Proof.
  destruct h as [r v|q v]; unfold available, matches_cap, backed.
  - destruct (same_value _ _) as [->|]; rewrite !andb_true_iff, N.ltb_lt, N.eqb_eq; intuition congruence.
  - destruct (B.little_endian _ _ _) as [bits|]; [|now rewrite andb_false_r].
    destruct (same_value _ _) as [->|]; rewrite !andb_true_iff, !N.leb_le, !N.eqb_eq; intuition congruence.
Qed.

Definition bottom rs s := C.top - allocated rs (pc s) (returns s).

Definition physical rs bound s :=
  C.stack + 256 <= C.top - bound /\
  depth rs (pc s :: returns s) <= bound /\
  C.top - bound <= bottom rs s /\
  Forall (backed s (bottom rs s)) (required rs (pc s) (returns s)).

Definition snapshot rs bound s :=
  (C.stack + 256 <=? C.top - bound) &&
  (depth rs (pc s :: returns s) <=? bound) &&
  forallb (available s (bottom rs s)) (required rs (pc s) (returns s)).

Theorem certify rs bound s : snapshot rs bound s = true -> physical rs bound s.
Proof.
  unfold snapshot, physical. rewrite !andb_true_iff, !N.leb_le, forallb_forall.
  intros [[area room] all]. split; [exact area|]. split; [exact room|]. split.
  - unfold bottom. pose proof (within rs (pc s) (returns s)). lia.
  - apply Forall_forall. intros h member. now apply verified, all.
Qed.

Theorem cursor rs bound s :
  physical rs bound s -> returns s <> [] ->
  bank s 2 = pointer (bottom rs s) /\ C.stack + 256 <= bottom rs s <= C.top.
Proof.
  intros [area [_ [low facts]]] call. split.
  - unfold required in facts. destruct (returns s) as [|p tail] eqn:stack; [contradiction|].
    unfold bottom. rewrite stack. exact (proj2 (proj2 (proj2 (Forall_inv facts)))).
  - unfold bottom in *. lia.
Qed.

Theorem reload s low q v :
  backed s low (Slot q v) ->
  forall rd, exists changes t, read s rd q 8 true = Some (changes,t) /\
    (rd <> 0 -> bank t rd = v).
Proof.
  intros [_ [_ [_ [ok [tagged [cap bytes]]]]]] rd.
  unfold read. change (N.to_nat 8) with 8%nat. rewrite bytes, cap, tagged, !N.eqb_refl.
  unfold loaded, write. rewrite ok. destruct (N.eqb_spec rd 0) as [->|].
  - do 2 eexists. split; [reflexivity|contradiction].
  - do 2 eexists. split; [reflexivity|]. cbn [bank]. unfold replace. now rewrite N.eqb_refl.
Qed.

Definition inside rs s e := (bottom rs s <=? A.address e) && (A.address e <? C.top).

(* The last checked state is immediately before the harness writes its
   verdict to the host. The write itself is outside the live stack. *)
Definition destination := C.Data 0 host (2^36) 255.
Definition verdict := 0x005fb023.

Definition closed text s :=
  (pc s =? halt - 4) && match returns s with
  | [] => matches_cap (bank s 2) (pointer C.top) &&
          matches_cap (bank s 31) destination &&
          (if same_value (bank s 5) (C.Scalar 1) then true else false) &&
          match fetch text (pc s) with Some w => w =? verdict | None => false end
  | _ => false
  end.

Fixpoint audit text rs bound n s :=
  negb (stopped s) && snapshot rs bound s &&
  match n with
  | O => closed text s
  | Datatypes.S k =>
      match fetch text (pc s) with
      | None => false
      | Some w =>
          match execute s w with
          | None => false
          | Some (es,t) => forallb (inside rs s) (flat_map access es) && audit text rs bound k t
          end
      end
  end.

Definition in_use rs s e := bottom rs s <= A.address e < C.top.

Lemma room rs bound s es :
  physical rs bound s -> forallb (inside rs s) es = true ->
  Forall (in_use rs s) es /\ Forall I.local_access es.
Proof.
  intros [area [_ [lower _]]]. rewrite forallb_forall. intro all.
  split; apply Forall_forall; intros e member; specialize (all e member);
    unfold inside in all; rewrite andb_true_iff, N.leb_le, N.ltb_lt in all;
    unfold in_use, I.local_access; lia.
Qed.

Lemma run text rs bound n s :
  audit text rs bound n s = true ->
  exists rows t, Steps text s rows t /\ length rows = n /\ Forall I.local_access (transfers rows).
Proof.
  revert s. induction n as [|n ih]; intros s checked.
  - exists [],s. repeat split; constructor.
  - cbn [audit] in checked. rewrite !andb_true_iff, negb_true_iff in checked.
    destruct checked as [[active_s ok] next].
    destruct (fetch text (pc s)) as [w|] eqn:fetched; [|discriminate].
    destruct (execute s w) as [[es u]|] eqn:issued; [|discriminate].
    rewrite andb_true_iff in next. destruct next as [safe later].
    destruct (ih _ later) as [rows [t [steps [len local]]]].
    exists (retired (pc s) w es :: rows),t. split; [econstructor; eassumption|].
    split; [cbn [length]; congruence|]. cbn [transfers flat_map effects]. apply Forall_app.
    exact (conj (proj2 (room _ _ _ _ (certify _ _ _ ok) safe)) local).
Qed.

Lemma remainder text rs bound n s :
  audit text rs bound n s = true ->
  forall rows t, Steps text s rows t -> (length rows <= n)%nat ->
    audit text rs bound (n - length rows) t = true.
Proof.
  revert s. induction n as [|n ih]; intros s ok rows t steps len;
    inversion steps as [|s' w es u tail last ready word ran more]; subst;
    try exact ok; [inversion len|].
  cbn [audit] in ok. rewrite word, ran in ok. apply andb_true_iff in ok as [_ next].
  exact (ih _ (proj2 (proj1 (andb_true_iff _ _) next)) _ _ more (proj2 (Nat.succ_le_mono _ _) len)).
Qed.

(* Retain both stages of the simulation. Only initialized bytes and
   defined capabilities may be recovered from the original prefix. *)
Section Lift.
Context (old : B.Stores) (s t v : Machine)
  (prior : D.MoreState old s t) (switched : I.aligned t v).

Lemma register r x :
  r < 32 -> valid x = true -> bank s r = x -> bank v r = x.
Proof.
  intros num ok value. rewrite (I.registers _ _ switched) by assumption.
  destruct (D.registers _ _ _ prior r) as [absent|same]; [rewrite absent in value; subst; discriminate|].
  now rewrite same.
Qed.

Lemma retained low h :
  C.stack + 256 <= low -> backed s low h -> backed v low h.
Proof.
  intros floor ok. destruct h as [r x|q x].
  - destruct ok as [num [valid_x [tagged live]]]. repeat split; auto using register.
  - destruct ok as [lower [upper [align [valid_x [tagged [cap bytes]]]]]].
    unfold backed. repeat split; try assumption.
    + rewrite (proj2 (I.bytes_and_tags _ _ switched q ltac:(lia))).
      destruct (D.capabilities _ _ _ prior (q / 8)) as [absent|same]; [rewrite absent in cap; subst; discriminate|].
      now rewrite same.
    + rewrite (PacketBlock.read_frame 8 q (memory v) (memory t)).
      * rewrite (D.bytes _ _ _ prior). now apply D.initialized.
      * intros a interval. apply (I.bytes_and_tags _ _ switched); lia.
Qed.

Lemma place : pc v = pc s /\ returns v = returns s /\ stopped v = stopped s.
Proof.
  rewrite (I.position _ _ switched), (I.shadow _ _ switched), (I.status _ _ switched).
  exact (conj (D.at_pc _ _ _ prior) (conj (D.links _ _ _ prior) (D.status _ _ _ prior))).
Qed.

Theorem recover rs bound :
  physical rs bound s -> physical rs bound v.
Proof.
  intros [area [fits [low homes]]]. destruct place as [pos [shadow _]].
  unfold physical, bottom. rewrite pos, shadow. split; [assumption|]. split; [assumption|].
  split; [assumption|]. apply Forall_forall. intros h member.
  apply retained; [unfold bottom in *; lia|].
  exact (proj1 (Forall_forall _ _) homes h member).
Qed.

Definition released text m :=
  pc m = halt - 4 /\ returns m = [] /\ bank m 2 = pointer C.top /\
  bank m 31 = destination /\ bank m 5 = C.Scalar 1 /\ fetch text (pc m) = Some verdict.

Definition next_access text rs m :=
  exists w es after, fetch text (pc m) = Some w /\ execute m w = Some (es,after) /\
    Forall (in_use rs m) (flat_map access es).

Definition protected text rs bound n m :=
  stopped m = false /\ physical rs bound m /\
  match n with
  | O => released text m
  | Datatypes.S _ => next_access text rs m
  end.

Theorem restore text rs bound n :
  audit text rs bound n s = true -> protected text rs bound n v.
Proof.
  destruct place as [pos [shadow status]].
  assert (here : audit text rs bound n s = true -> snapshot rs bound s = true /\ stopped s = false /\
      match n with
      | O => closed text s = true
      | Datatypes.S _ => exists w es u, fetch text (pc s) = Some w /\ execute s w = Some (es,u) /\
          forallb (inside rs s) (flat_map access es) = true
      end).
  { intro that. destruct n; cbn [audit] in that; rewrite !andb_true_iff, negb_true_iff in that;
      destruct that as [[running ok] done].
    all: split; [assumption|]; split; [assumption|].
    - exact done.
    - destruct (fetch text (pc s)) as [w|]; [|discriminate].
      destruct (execute s w) as [[es u]|] eqn:issued; [|discriminate].
      exists w,es,u. split; [reflexivity|]. split; [exact issued|apply andb_true_iff in done; tauto]. }
  intro checked. destruct (here checked) as [ok [running next]].
  pose proof (certify _ _ _ ok) as current. split; [now rewrite status|].
  split; [now apply recover|]. destruct n.
  - unfold released, closed in *. rewrite pos, shadow. rewrite andb_true_iff, N.eqb_eq in next.
    destruct next as [at_host clean]. destruct (returns s); [|discriminate].
    destruct (fetch text (pc s)) as [w|] eqn:fetched; [|now rewrite andb_false_r in clean].
    unfold matches_cap in clean. rewrite !andb_true_iff, !N.eqb_eq in clean.
    destruct clean as [[[[_ sp] [_ dest]] msg] ->].
    destruct (same_value (bank s 2) (pointer C.top)) as [stack_top|]; [|discriminate].
    destruct (same_value (bank s 31) destination) as [target|]; [|discriminate].
    destruct (same_value (bank s 5) (C.Scalar 1)) as [result|]; [|discriminate].
    split; [exact at_host|]. split; [reflexivity|]. repeat split; apply register; assumption || reflexivity.
  - destruct next as [w [es [u [fetch_s [issued inside_s]]]]].
    destruct (D.instruction _ _ _ prior _ _ _ issued) as [u' [taken _]].
    destruct (room _ _ _ _ current inside_s) as [above local].
    destruct (I.instruction _ _ switched w _ _ taken local) as [after [actual _]].
    exists w,es,after. split; [now rewrite pos|]. split; [exact actual|].
    unfold in_use, bottom. now rewrite pos, shadow.
Qed.
End Lift.

(* A visit may stop after any number of linked steps, with any finite
   schedule of completed switches. It can also have no switches at all. *)
Definition safe i rs bound n :=
  exists rows t, Steps (F.linked i) start rows t /\ length rows = n /\
    Forall I.local_access (transfers rows) /\
    forall prior old saved, (forall r, 2 <= r <= 30 -> valid (prior r) = true) ->
    let s := D.previous prior old saved in
    forall plan linked log v, (length linked <= n)%nat ->
    S.visit (F.linked i) plan s linked log v ->
    linked = firstn (length linked) rows /\
    protected (F.linked i) rs bound (n - length linked) v.

Theorem prefixes i rs bound n :
  audit (F.linked i) rs bound n start = true -> safe i rs bound n.
Proof.
  intro checked. destruct (run _ _ _ _ _ checked) as [rows [t [ran [len local]]]].
  exists rows,t. split; [exact ran|]. split; [exact len|]. split; [exact local|].
  intros prior old saved legal s plan linked log v count visit.
  pose proof (D.starting prior old saved) as initial.
  destruct (D.replay _ _ _ _ old ran s initial) as [final [full _]].
  destruct (PacketResumedControl.recover i s rows final plan linked log v
    (PacketRegisters.init _ _ _ legal) full local ltac:(lia) visit) as [front [u [actual aligned]]].
  destruct (I.split_execution _ _ _ _ ran linked (skipn (length linked) rows)
    ltac:(rewrite <- (firstn_skipn (length linked) rows) at 1; now rewrite <- front at 1))
    as [cut [first _]].
  destruct (D.replay _ _ _ _ old first s initial) as [other [before ext]].
  destruct (S.unique _ _ _ _ actual _ _ before eq_refl) as [_ ->].
  split; [exact front|]. exact (restore _ _ _ _ ext aligned _ _ _ _ (remainder _ _ _ _ _ checked _ _ first count)).
Qed.

End PacketPhysicalStack.
