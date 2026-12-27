(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Bool.Bool Lists.List NArith.NArith Lia.
Require Import packet_guard_words packet_entry_exclusion packet_entry_bridge.
Import ListNotations.

(* Control-flow projection of the [protected images](../README.md#protected-packet-histories).
   The linked scalar profile supplies the semantics of sequential instructions.
   Conditions outside the guard can go either way. Indirect returns must use
   their own saved continuation. Traps, asynchronous entry and arbitrary
   initial code authority are outside this relation. *)
Module PacketImageFlow.
Module G := PacketGuardWords.
Module E := PacketEntryExclusion.
Module B := PacketEntryBridge.
Local Open Scope N_scope.

Record Layout := layout {
  before : list N;
  after : list N;
  component : list N;
  raw : N
}.

Definition base := 0x80000000.
Definition extent (xs : list N) := 4 * N.of_nat (length xs).
Definition site i := base + extent (before i).
Definition resume i := site i + 16.
Definition guard i := resume i + extent (after i).
Definition body i := guard i + G.jump_offset + 12.
Definition limit i := body i + extent (component i).

(* auipcc c14, 0; cincoffsetimm c14, c14, delta; csealentry c14, c14;
   cjalr cra, c14, 0. Only the first PC is a legal incoming destination. *)
Definition sentry i :=
  [0x717; 0x7175b + (guard i - site i) * 2^20; 0xff17075b; 0x700e7].

Definition linked i :=
  before i ++ sentry i ++ after i ++ G.words (guard i) (raw i) ++ component i.

Definition aligned pc := pc mod 4 =? 0.
Definition outside i pc :=
  aligned pc && (base <=? pc) && ((pc <=? site i) || (resume i <=? pc)) && (pc <? guard i).
Definition inside i pc := aligned pc && (body i <=? pc) && (pc <? limit i).

(* The PC is above the largest negative displacement in both formats.
   Decode the sign bit by subtracting its weight from the positive part. *)
Definition bits w lo width := N.land (N.shiftr w lo) (2^width - 1).

Definition branch_pc pc w :=
  pc + 2 * bits w 8 4 + 32 * bits w 25 6 + 2048 * bits w 7 1 -
    4096 * bits w 31 1.

Definition jump_pc pc w :=
  pc + 2 * bits w 21 10 + 2048 * bits w 20 1 + 4096 * bits w 12 8 -
    1048576 * bits w 31 1.

(* Each alternative replaces the top of the continuation stack. A call
   puts the callee ahead of its return address. A return pops one frame.
   Reject unknown forms, including every other indirect jump. *)
Definition successors pc w : list (list N) :=
  let opcode := bits w 0 7 in
  let rd := bits w 7 5 in
  if opcode =? 0x63 then [[pc + 4]; [branch_pc pc w]]
  else if opcode =? 0x6f then
    if rd =? 0 then [[jump_pc pc w]]
    else if rd =? 1 then [[jump_pc pc w; pc + 4]]
    else []
  else if w =? 0x8067 then [[]]
  else if existsb (N.eqb opcode)
      [0x03; 0x0f; 0x13; 0x17; 0x1b; 0x23; 0x33; 0x37; 0x3b; 0x5b] ||
          (w =? 0x342022f3)
       then [[pc + 4]]
       else [].

Fixpoint cells pc (ws : list N) :=
  match ws with
  | [] => []
  | w :: rest => (pc, w) :: cells (pc + 4) rest
  end.

Definition code i :=
  cells base (before i) ++ cells (resume i) (after i) ++ cells (body i) (component i).

Definition closed i (cell : N * N) :=
  let '(pc, w) := cell in
  let region := if pc <? guard i then outside i else inside i in
  match successors pc w with
  | [] => false
  | choices => region pc && forallb (forallb region) choices
  end.

Definition accepts i :=
  outside i base && outside i (resume i) && inside i (raw i) &&
  (guard i - site i <? 2048) && (raw i - (guard i + G.jump_offset) <? 2^20) &&
  (limit i <=? 2^36) && forallb (closed i) (code i).

(* An annotation records the capability fields at the most recent active
   guard invocation. It is proof data. It does not affect fetch or branching. *)
Definition frame := (N * option E.EntryArgs)%type.
Definition valid i (f : frame) : Prop :=
  match snd f with
  | None => outside i (fst f) = true
  | Some args => inside i (fst f) = true /\ B.call_address_bounded args /\
                 E.run_entry_guard args = E.ReachRaw
  end.

Definition dispatch i args r : list frame :=
  if G.run G.program args r
  then [(raw i, Some args); (resume i, None)]
  else [(resume i, None)].

Inductive step i : list frame -> list frame -> Prop :=
| LocalStep pc w context rest next :
    In (pc, w) (code i) -> In next (successors pc w) ->
    step i ((pc, context) :: rest) (map (fun dst => (dst, context)) next ++ rest)
| EntryStep args r context rest :
    B.call_address_bounded args ->
    step i ((site i, context) :: rest) (dispatch i args r ++ rest).

Inductive reachable i : list frame -> Prop :=
| Start : reachable i [(base, None)]
| Advance stack next : reachable i stack -> step i stack next -> reachable i next.

Lemma regions_disjoint i pc :
  outside i pc = true -> inside i pc = true -> False.
Proof.
  unfold outside, inside, body. rewrite !andb_true_iff, N.ltb_lt, N.leb_le.
  intros [_ small] [[_ large] _]. apply N.leb_le in large. lia.
Qed.

Lemma targets_closed i pc w next :
  accepts i = true -> In (pc, w) (code i) -> In next (successors pc w) ->
  forall dst, In dst next ->
    (outside i pc = true -> outside i dst = true) /\
    (inside i pc = true -> inside i dst = true).
Proof.
  unfold accepts. intros accepted member choice dst edge.
  apply andb_true_iff in accepted as [_ all].
  apply forallb_forall with (x := (pc, w)) in all; [|exact member].
  unfold closed in all.
  destruct (successors pc w) as [|x xs] eqn:cases; [contradiction|].
  apply andb_true_iff in all as [src targets].
  apply forallb_forall with (x := next) in targets; [|exact choice].
  apply forallb_forall with (x := dst) in targets; [|exact edge].
  destruct (pc <? guard i); split; intros ok; try exact targets;
    exfalso; apply (regions_disjoint i pc); assumption.
Qed.

Theorem frame_preservation i stack next :
  accepts i = true -> step i stack next ->
  Forall (valid i) stack -> Forall (valid i) next.
Proof.
  intros accepted transition safe.
  inversion transition as [pc w context rest choices member choice|args r context rest bounds]; subst;
    inversion safe as [|f tail head tails]; subst;
    apply Forall_app; split; try exact tails.
  - apply Forall_forall. intros frame' item.
    apply in_map_iff in item as [dst [<- edge]].
    destruct (targets_closed i pc w choices accepted member choice dst edge) as [outer inner].
    destruct context; cbn [valid fst snd] in *; intuition.
  - unfold accepts in accepted. rewrite !andb_true_iff in accepted.
    destruct accepted as [[[[[[_ outer] inner] _] _] _] _].
    pose proof (G.guard_decision args r bounds) as decision.
    assert (cont : Forall (valid i) [(resume i, None)]).
    { constructor; [exact outer|constructor]. }
    unfold dispatch. destruct (G.run G.program args r); [|exact cont].
    constructor; [|exact cont]. exact (conj inner (conj bounds (eq_sym decision))).
Qed.

Theorem stack_safety i stack :
  accepts i = true -> reachable i stack -> Forall (valid i) stack.
Proof.
  intros accepted path. induction path as [|stack next _ ih].
  - constructor; [|constructor]. cbn [valid fst snd].
    unfold accepts in accepted. rewrite !andb_true_iff in accepted. tauto.
  - eapply frame_preservation; eassumption.
Qed.

Theorem no_bypass i pc context rest :
  accepts i = true -> reachable i ((pc, context) :: rest) ->
  inside i pc = true ->
  exists args, context = Some args /\ B.call_address_bounded args /\
               E.run_entry_guard args = E.ReachRaw.
Proof.
  intros accepted path inner.
  pose proof (stack_safety i _ accepted path) as safe.
  inversion safe as [|f fs head tail]; subst.
  destruct context as [args|]; cbn [valid fst snd] in head.
  - exists args. tauto.
  - exfalso. exact (regions_disjoint i pc head inner).
Qed.

Theorem refused_call i args r :
  B.call_address_bounded args -> E.run_entry_guard args = E.ExitRefuse 1 ->
  dispatch i args r = [(resume i, None)].
Proof.
  intros bounds refusal.
  rewrite <- (G.guard_decision args r bounds) in refusal.
  unfold dispatch. destruct (G.run G.program args r); [discriminate|reflexivity].
Qed.

(* A binding has to account for the entire executable segment, including
   all words outside the observed trace, and the exact transfer addresses. *)
Definition certified i text entry continuation target : Prop :=
  linked i = text /\ guard i = entry /\ resume i = continuation /\ raw i = target /\
  accepts i = true /\
  forall pc context rest, reachable i ((pc, context) :: rest) -> inside i pc = true ->
    exists args, context = Some args /\ B.call_address_bounded args /\
                 E.run_entry_guard args = E.ReachRaw.

Theorem certify i text entry continuation target :
  linked i = text -> guard i = entry -> resume i = continuation -> raw i = target ->
  accepts i = true -> certified i text entry continuation target.
Proof.
  intros words start back dest closed_image.
  repeat split; try assumption. intros. eapply no_bypass; eassumption.
Qed.

End PacketImageFlow.
