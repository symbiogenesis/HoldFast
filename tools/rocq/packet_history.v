(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool NArith.NArith Lia.
Require Import packet_authored_core packet_guarded_resources packet_result_storage.
Import ListNotations PacketAuthoredCore.

Module PacketHistory.
Module P := PacketResultStorage.
Module H := PacketGuardedResources.
Module G := H.G.
Module B := H.B.
Module R := H.R.

Definition equivalent x y := forall q, B.last_write x q = B.last_write y q.

(* The [publisher](../toolchain/PacketClightPublish.v#framing_to_success)
   copies the writable descriptor, then clears its last word. No caller
   observation is permitted between these two writes. *)
Definition publication args after dst exit :=
  match exit with
  | ExitAccepted _ =>
      let fields := fun i => if N.eqb i 48 then 1%N else P.encoded dst exit i in
      let copied := P.push (P.output args) fields after 52 in
      P.push (P.output args + 48) (fun _ => 0%N) copied 4
  | _ => P.publish args after dst exit
  end.

Theorem publication_agrees args after dst exit :
  equivalent (publication args after dst exit) (P.publish args after dst exit).
Proof.
  intros q. destruct exit as [| | | |n]; try reflexivity.
  unfold publication, P.publish. set (base := P.output args).
  destruct (N.le_gt_cases base q), (N.lt_ge_cases q (base + 52)); try
    (rewrite !(proj2 (P.push_at _ _ _ _)) by lia; reflexivity).
  set (i := (q - base)%N). replace q with (base + i)%N by (unfold i; lia).
  rewrite (proj1 (P.push_at base (P.encoded dst (ExitAccepted n)) after 52)) by (unfold i; lia).
  destruct (N.lt_ge_cases i 48).
  - rewrite (proj2 (P.push_at _ _ _ 4)) by lia.
    rewrite (proj1 (P.push_at _ _ _ 52)) by lia.
    now rewrite (proj2 (N.eqb_neq i 48) ltac:(lia)).
  - replace (base + i)%N with (base + 48 + (i - 48))%N by lia.
    rewrite (proj1 (P.push_at _ _ _ 4)) by (unfold i; lia).
    assert (last : i = 48%N \/ i = 49%N \/ i = 50%N \/ i = 51%N) by (unfold i; lia).
    destruct last as [-> |[-> |[-> | ->]]]; reflexivity.
Qed.

Section Transport.
Context (x y : B.Stores) (eq : equivalent x y).

Lemma scalar offset width : B.little_endian x offset width = B.little_endian y offset width.
Proof.
  revert offset. induction width as [|n ih]; intro offset; [reflexivity |].
  cbn [B.little_endian]. now rewrite eq, ih.
Qed.

Lemma descriptor a mode : B.decode_descriptor x a mode = B.decode_descriptor y a mode.
Proof. apply H.unchanged_descriptor. intros. apply eq. Qed.

Lemma fields args dst exit : P.result_bytes args dst exit y -> P.result_bytes args dst exit x.
Proof.
  intros [values written]. split.
  - intro f. unfold P.read_field. rewrite scalar. exact (values f).
  - intros q member. unfold B.written. rewrite eq. exact (written q member).
Qed.

(* A context can update the rest of memory, including while a descriptor
   is copied. Transport backing and caller access on the arena alone. *)
Context (args : G.EntryArgs) (dst : Layout.Span) (arena size : N)
        (same : forall q, (arena <= q < arena + size)%N ->
          B.last_write x q = B.last_write y q).
Local Abbreviation mem := (H.bank args dst).

Lemma backing layout s :
  @R.backed mem y arena size layout s -> @R.backed mem x arena size layout s.
Proof.
  intros [rep [extent [rd loads]]].
  split; [exact rep |]. split; [exact extent |]. split; [exact rd |].
  intros i hi a. destruct (loads i hi) as [base [inside [bound value]]].
  split; [exact base |]. split; [exact inside |]. split; [exact bound |].
  cbn [R.load H.bank]. rewrite same by exact inside. exact value.
Qed.

Context (inp : PacketInput)
        (dest : Layout.represents size (pi_destination inp))
        (packet : Layout.represents size (pi_packet inp)).

Lemma in_arena layout i :
  Layout.represents size layout -> i < N.to_nat (Layout.length layout) ->
  (arena <= R.at_offset (R.start arena layout) i < arena + size)%N.
Proof. unfold R.at_offset, R.start. intros [_ fits]. lia. Qed.

(* The loan state and the destination's write authority do not depend on
   how many times an address was written. A successful owner write adds
   the same byte to both histories and preserves all other observations. *)
Lemma reuse :
  @R.reuse mem y arena inp R.Caller.restored -> @R.reuse mem x arena inp R.Caller.restored.
Proof.
  intros reuse_y sig i v hi hv a.
  pose proof (in_arena _ _ dest hi) as inside.
  destruct (reuse_y sig i v hi hv) as [next [step [written [_ [kept grant]]]]].
  exists (@R.put mem x a v).
  assert (move : next = @R.put mem y a v /\
    @R.owner_write mem x (R.start arena (pi_destination inp)) (pi_dst_len inp)
      sig R.Caller.restored i v = Some (@R.put mem x a v)).
  { unfold R.owner_write in step |- *. cbn [R.load H.bank] in step |- *.
    rewrite same by exact inside. destruct (_ && _); [|discriminate].
    destruct (option_map _ _); [|discriminate].
    destruct R.Caller.restored_reusable as [_ [_ [_ [_ action]]]].
    rewrite (proj1 (action _ _ _)) in step |- *.
    injection step as <-. now split. }
  destruct move as [same_next commit]. subst next. split; [exact commit |].
  assert (keep : forall q, (arena <= q < arena + size)%N ->
      @R.load mem (@R.put mem x a v) q = @R.load mem (@R.put mem y a v) q).
  { intros q hq. cbn [H.bank R.load R.put B.last_write]. now rewrite same by exact hq. }
  split; [rewrite keep by exact inside; exact written |]. split.
  - intros q ne. cbn [H.bank R.load R.put B.last_write].
    now rewrite (proj2 (N.eqb_neq a q) (not_eq_sym ne)).
  - split; [|exact grant]. intros j hj p apart.
    rewrite keep by exact (in_arena _ _ packet hj). exact (kept j hj apart).
Qed.

Lemma access result :
  @R.access mem y arena size inp result -> @R.access mem x arena size inp result.
Proof.
  destruct result as [err |[n view]]; [apply reuse |].
  intros [bytes [readonly [reads [writes [close after]]]]].
  split; [exact (backing _ _ bytes) |]. split; [exact readonly |]. split.
  - intros sig i. specialize (reads sig i). unfold R.read_view in reads |- *.
    destruct (Nat.ltb _ _) eqn:hi; [|exact reads].
    apply Nat.ltb_lt in hi.
    destruct bytes as [[_ fits] [[_ length] _]].
    unfold R.returned_layout in fits, length. cbn [Layout.cursor Layout.length] in fits, length.
    cbn [H.bank R.load]. rewrite same by (unfold R.at_offset, R.start; lia). exact reads.
  - split.
    + intros sig i v. specialize (writes sig i v). unfold R.owner_write in writes |- *.
      cbn [H.bank R.load] in writes |- *.
      destruct (_ && _) eqn:valid; [|reflexivity].
      apply andb_true_iff in valid as [hi _]. apply Nat.ltb_lt in hi.
      rewrite same by exact (in_arena _ _ dest hi).
      destruct (option_map _ _); [|reflexivity].
      reflexivity.
    + exact (conj close (reuse after)).
Qed.
End Transport.

Section Correspondence.
Context (extracted_model : AuthoredCoreModel)
        (erased_run : P.E.span -> P.E.span -> option (P.E.result * P.E.span))
        (binding_stored_result : P.stored_execution extracted_model erased_run).

Definition destination_writes args stores dst pkt :=
  let inp := H.snapshot args stores dst pkt in
  let st := eval_authored_core extracted_model inp in
  @R.apply_writes (H.bank args dst) stores (R.start (H.origin args) dst) st inp.

Definition ordered args stores dst pkt :=
  publication args (destination_writes args stores dst pkt) dst (classifier_exit (H.snapshot args stores dst pkt)).

Definition replay args stores :=
  match H.prepare args stores with
  | Some (dst, pkt) => Some (ordered args stores dst pkt)
  | None => None
  end.

(* The [projection](../toolchain/packet_history.py#Trace) supplies observed
   guard fields and writes to the four caller objects. No pre-decoded span,
   expected exit, or assumed post-state enters the checker. *)
Definition agrees args stores writes :=
  exists dst pkt,
  H.prepare args stores = Some (dst, pkt) /\
  H.protected args stores dst pkt /\
  let inp := H.snapshot args stores dst pkt in
  let observed := writes ++ stores in
  let arena := H.origin args in
  let mem := H.bank args dst in
  let d := H.span args stores dst true in
  let p := H.span args stores pkt (H.packet_writable args stores) in
  observed = ordered args stores dst pkt /\
  equivalent observed (P.publish args (destination_writes args stores dst pkt) dst (classifier_exit inp)) /\
  H.describe args observed = Some (dst, pkt) /\
  match erased_run d p with
  | None => False
  | Some (result, post) =>
      let exit := R.observe (P.C.observe result) in
      exit = classifier_exit inp /\
      P.result_bytes args dst exit observed /\
      B.decode_descriptor observed (P.view_address args) false =
        match exit with ExitAccepted n => Some (R.returned_layout dst n) | _ => None end /\
      @R.backed mem observed arena G.ARENA_SIZE dst post /\
      @R.backed mem observed arena G.ARENA_SIZE pkt p /\
      @R.access mem observed arena G.ARENA_SIZE inp result /\
      H.authority args dst pkt result
  end.

Theorem replay_sound args stores writes :
  replay args stores = Some (writes ++ stores) -> agrees args stores writes.
Proof.
  unfold replay. destruct (H.prepare args stores) as [[dst pkt]|] eqn:ready; [|discriminate].
  injection 1 as checked.
  exists dst, pkt. split; [exact ready |]. split; [exact (proj1 (H.resource_inputs _ _ _ _ ready)) |].
  intros inp observed arena mem d p. split; [exact (eq_sym checked) |].
  assert (equal : equivalent observed (P.publish args (destination_writes args stores dst pkt)
    dst (classifier_exit inp))).
  { unfold observed. rewrite <- checked. apply publication_agrees. }
  split; [exact equal |].
  pose proof (binding_stored_result args stores dst pkt ready) as stored.
  cbv zeta in stored. fold inp arena mem d p in stored.
  destruct (erased_run d p) as [[result post]|]; [|contradiction].
  destruct stored as [exit [values [view [described [_ [dest [input [rights authority]]]]]]]].
  unfold destination_writes in equal. fold inp arena mem in equal. rewrite <- exit in equal.
  split.
  - unfold H.describe. rewrite !(descriptor _ _ equal). exact described.
  - split; [exact exit |]. split; [exact (fields _ _ equal _ _ _ values) |].
    split; [now rewrite (descriptor _ _ equal) |].
    pose proof (proj1 (H.resource_inputs _ _ _ _ ready)) as entry.
    pose proof (Layout.destination_representation _ _ _ _ entry) as df.
    pose proof (Layout.packet_representation _ _ _ _ entry) as pf.
    split; [exact (backing _ _ args dst _ _ (fun q _ => equal q) _ _ dest) |].
    split; [exact (backing _ _ args dst _ _ (fun q _ => equal q) _ _ input) |].
    exact (conj (access _ _ args dst arena G.ARENA_SIZE (fun q _ => equal q) inp df pf _ rights) authority).
Qed.

(* Events refer only to the four caller objects. Stack spills stay with the
   [frame checker](../toolchain/packet_entry.py#ActiveCall). *)
Inductive Event := Read (address byte : N) | Write (address byte : N).

Definition reads_allowed inp :=
  match classifier_exit inp with
  | ExitFramingShort => 0%N
  | ExitBadMagicOrFlags | ExitLengthOutOfBounds => 4%N
  | ExitChecksumRejected | ExitAccepted _ => (4 + N.of_nat (pi_raw_len inp))%N
  end.

Definition framing args :=
  flat_map (fun base => map (fun i => (base + N.of_nat i)%N) (seq 8 16))
           [H.destination args; H.packet args].

Definition inside base width a := (base <=? a)%N && (a <? base + width)%N.

Definition readable args inp a :=
  inside (H.destination args) 36 a || inside (H.packet args) 36 a ||
  inside (P.output args) 52 a ||
  inside (R.start (H.origin args) (pi_packet inp)) (reads_allowed inp) a.

Definition ready args (pending : list N) a :=
  negb (inside (H.origin args) G.ARENA_SIZE a) || Nat.eqb (length pending) 0.

Fixpoint effects (stores : B.Stores) (events : list Event) :=
  match events with
  | [] => stores
  | Read _ _ :: rest => effects stores rest
  | Write a v :: rest => effects ((a, Some v) :: stores) rest
  end.

Fixpoint check args inp pending stores events :=
  match events with
  | [] => true
  | Read a v :: rest =>
      ready args pending a && readable args inp a &&
      match B.last_write stores a with
      | Some b => N.eqb b v && check args inp (remove N.eq_dec a pending) stores rest
      | None => false
      end
  | Write a v :: rest =>
      ready args pending a && check args inp pending ((a, Some v) :: stores) rest
  end.

(* The metadata reads can occur in either order, and repeats do not
   discharge any other address. Every read sees the latest scalar write. *)
Inductive Valid args inp : list N -> B.Stores -> list Event -> Prop :=
| Done pending stores : Valid args inp pending stores []
| Load pending stores a v rest :
    (inside (H.origin args) G.ARENA_SIZE a = true -> pending = []) ->
    readable args inp a = true ->
    B.last_write stores a = Some v ->
    Valid args inp (remove N.eq_dec a pending) stores rest ->
    Valid args inp pending stores (Read a v :: rest)
| Store pending stores a v rest :
    (inside (H.origin args) G.ARENA_SIZE a = true -> pending = []) ->
    Valid args inp pending ((a, Some v) :: stores) rest ->
    Valid args inp pending stores (Write a v :: rest).

Lemma ready_sound args pending a :
  ready args pending a = true ->
  inside (H.origin args) G.ARENA_SIZE a = true -> pending = [].
Proof. unfold ready. intros h hit. rewrite hit in h. now destruct pending. Qed.

Theorem check_sound args inp pending stores events :
  check args inp pending stores events = true ->
  Valid args inp pending stores events.
Proof.
  revert pending stores. induction events as [|[a v|a v] rest ih]; intros pending stores h.
  - constructor.
  - cbn [check] in h. apply andb_true_iff in h as [access rest_ok].
    apply andb_true_iff in access as [early allowed].
    destruct (B.last_write stores a) as [b|] eqn:last; [|discriminate].
    apply andb_true_iff in rest_ok as [same tail]. apply N.eqb_eq in same. subst b.
    constructor; [now apply ready_sound |exact allowed |exact last |now apply ih].
  - cbn [check] in h. apply andb_true_iff in h as [early tail].
    constructor; [now apply ready_sound |now apply ih].
Qed.

Lemma effects_initial stores events :
  effects stores events = effects [] events ++ stores.
Proof.
  assert (extend : forall xs ys, effects (xs ++ ys) events = effects xs events ++ ys).
  { induction events as [|[a v|a v] rest ih]; intros xs ys; cbn [effects]; try reflexivity.
    - apply ih.
    - apply (ih ((a, Some v) :: xs) ys). }
  exact (extend [] stores).
Qed.

Definition observed args stores events :=
  agrees args stores (effects [] events) /\
  exists dst pkt,
    H.prepare args stores = Some (dst, pkt) /\
    Valid args (H.snapshot args stores dst pkt) (framing args) stores events.

Definition checked args stores events :=
  match H.prepare args stores with
  | Some (dst, pkt) => check args (H.snapshot args stores dst pkt) (framing args) stores events
  | None => false
  end.

Theorem observed_sound args stores events :
  replay args stores = Some (effects stores events) ->
  checked args stores events = true ->
  observed args stores events.
Proof.
  intros replayed safe. split.
  - apply replay_sound. now rewrite effects_initial in replayed.
  - unfold checked in safe.
    destruct (H.prepare args stores) as [[dst pkt]|]; [|discriminate].
    exists dst, pkt. split; [reflexivity |now apply check_sound].
Qed.
End Correspondence.
End PacketHistory.
