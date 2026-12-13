(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool NArith.NArith Lia.
Require Import packet_authored_core sync_core packet_caller.
Import ListNotations PacketAuthoredCore SyncCore.

Module PacketResources.
Module Caller := PacketCaller.

(* A projection of one [backing arena](packet_span_layout.v). A missing byte
   is uninitialized. Physical write access is stable under ordinary byte
   stores. The [caller](packet_caller.v) must separately own the loan. *)
Record Bank := {
  memory : Type;
  load : memory -> N -> option nat;
  writable : memory -> N -> Prop;
  put : memory -> N -> nat -> memory;
  byte_law : forall h a v, writable h a -> v < 256 ->
    load (put h a v) a = Some v /\
    (forall q, q <> a -> load (put h a v) q = load h q) /\
    (forall q, writable h q -> writable (put h a v) q)
}.

Arguments load {b}.
Arguments writable {b}.
Arguments put {b}.

Definition at_offset (base : N) (i : nat) := (base + N.of_nat i)%N.
Definition start (arena : N) (s : Layout.Span) := (arena + Layout.cursor s)%N.

Fixpoint prefix {B : Bank} (h : memory B) (base : N) (value : nat -> nat) (n : nat) :=
  match n with
  | 0 => h
  | S i => put (prefix h base value i) (at_offset base i) (value i)
  end.

Lemma prefix_law {B : Bank} (h : memory B) base value n :
  (forall i, i < n -> writable h (at_offset base i) /\ value i < 256) ->
  let after := prefix h base value n in
  (forall i, load after (at_offset base i) =
    if i <? n then Some (value i) else load h (at_offset base i)) /\
  (forall q, (forall i, i < n -> q <> at_offset base i) -> load after q = load h q) /\
  (forall q, writable h q -> writable after q).
Proof.
  induction n as [|n IH]; intro valid; cbn [prefix].
  - repeat split; auto.
  - destruct (IH (fun i lt => valid i (Nat.lt_trans i n (S n) lt (Nat.lt_succ_diag_r n))))
      as [bytes [frame stable]].
    destruct (valid n (Nat.lt_succ_diag_r _)) as [access octet].
    destruct (byte_law B _ _ _ (stable _ access) octet) as [same [other keep]].
    split.
    + intro i. destruct (Nat.eq_dec i n) as [-> | ne].
      * rewrite (proj2 (Nat.ltb_lt n (S n)) (Nat.lt_succ_diag_r n)). exact same.
      * rewrite other, bytes by (unfold at_offset; lia).
        destruct (Nat.ltb_spec0 i n), (Nat.ltb_spec0 i (S n)); try reflexivity; lia.
    + split; [|auto]. intros q apart.
      rewrite other by (apply apart; lia). apply frame. intros. apply apart. lia.
Qed.

Definition scrub_count (st : ExecState) := if es_work_scrubbed st then 8 else 0.
Definition copy_count (st : ExecState) (inp : PacketInput) :=
  if es_payload_copied st then 4 + pi_raw_len inp else 0.

(* Replay the scrub followed by header and payload writes. Each prefix
   uses the original [packet bytes](packet_authored_core.v). *)
Definition apply_writes {B : Bank} (h : memory B) base st inp :=
  let zeroed := prefix h base (fun _ => 0) (scrub_count st) in
  prefix zeroed base (packet_byte inp) (copy_count st inp).

Lemma write_extents m inp before :
  erase_proof_steps (core_steps m) = canonical_runtime_steps ->
  let st := eval_authored_core m inp in
  scrub_count st = (if framing_ok inp then 8 else 0) /\
  copy_count st inp <= scrub_count st /\ copy_count st inp <= pi_pkt_len inp /\
  forall i, destination_byte_after_execution st inp before i =
    if i <? copy_count st inp then packet_byte inp i
    else if i <? scrub_count st then 0 else before i.
Proof.
  intro canonical.
  destruct (classifier_exit inp) as [| | | |n] eqn:exit.
  5: {
    destruct (authored_core_accepted_destination_matches_reference m inp n before canonical exit)
      as [_ [limit [packet [_ bytes]]]].
    rewrite <- authored_core_proof_erasure_preserves_semantics, canonical, eval_canonical_cases in bytes |- *.
    unfold classifier_exit in exit.
    destruct (framing_ok inp), (header_ok inp), (length_ok inp), (checksum_ok inp);
      try discriminate.
    injection exit as e. subst n.
    split; [reflexivity |]. split; [change (4 + pi_raw_len inp <= 8); lia |].
    split; [exact packet | exact bytes].
  }
  all: rewrite <- authored_core_proof_erasure_preserves_semantics, canonical, eval_canonical_cases;
    unfold classifier_exit in exit;
    destruct (framing_ok inp), (header_ok inp), (length_ok inp), (checksum_ok inp);
    try discriminate; repeat split; try apply Nat.le_0_l; intros [|i]; reflexivity.
Qed.

Definition initialized {B : Bank} (h : memory B) arena size inp before :=
  Layout.represents size (pi_destination inp) /\
  Layout.represents size (pi_packet inp) /\
  (forall i, i < pi_dst_len inp ->
    let a := at_offset (start arena (pi_destination inp)) i in
    writable h a /\ load h a = Some (before i) /\ before i < 256) /\
  (forall i, i < pi_pkt_len inp ->
    load h (at_offset (start arena (pi_packet inp)) i) = Some (packet_byte inp i) /\
    packet_byte inp i < 256).

Definition separated arena inp :=
  framing_ok inp = true ->
  forall i j, i < pi_dst_len inp -> j < pi_pkt_len inp ->
    at_offset (start arena (pi_packet inp)) j <> at_offset (start arena (pi_destination inp)) i.

Definition preserves {B : Bank} (h after : memory B) arena inp before st :=
  let base := start arena (pi_destination inp) in
  (forall i, i < pi_dst_len inp ->
    writable after (at_offset base i) /\
    load after (at_offset base i) = Some (destination_byte_after_execution st inp before i)) /\
  (forall q, (forall i, i < 8 -> q <> at_offset base i) -> load after q = load h q) /\
  (forall i, i < pi_pkt_len inp ->
    load after (at_offset (start arena (pi_packet inp)) i) = Some (packet_byte inp i)) /\
  separated arena inp /\ (classifier_exit inp = ExitFramingShort -> after = h).

Lemma backing arena s i : i < N.to_nat (Layout.length s) ->
  Layout.backing_byte arena s (at_offset (start arena s) i).
Proof. unfold Layout.backing_byte, at_offset, start. lia. Qed.

Theorem arena_preservation m {B : Bank} (h : memory B) arena size inp before :
  erase_proof_steps (core_steps m) = canonical_runtime_steps ->
  initialized h arena size inp before ->
  let st := eval_authored_core m inp in
  preserves h (apply_writes h (start arena (pi_destination inp)) st inp) arena inp before st.
Proof.
  intros canonical [dst [pkt [dest packet]]].
  destruct (write_extents m inp before canonical) as [count [copied [bounded bytes]]].
  set (st := eval_authored_core m inp) in *.
  set (base := start arena (pi_destination inp)) in *.
  assert (apart : separated arena inp).
  { intros framed i j hi hj eq.
    rewrite <- authored_framing_matches_reference in framed.
    destruct (authored_framing_accepts_disjoint_backing arena size inp dst pkt framed)
      as [_ [_ disjoint]].
    apply (disjoint (at_offset base i)); [now apply backing |].
    unfold base. rewrite <- eq. now apply backing. }
  assert (work : scrub_count st <= pi_dst_len inp).
  { rewrite count. destruct (framing_ok inp) eqn:framed; [|lia].
    unfold framing_ok in framed. rewrite !andb_true_iff, !Nat.leb_le in framed. tauto. }
  destruct (prefix_law h base (fun _ => 0) (scrub_count st))
    as [zeroed [outside ready]].
  { intros i hi. split; [apply dest |]; lia. }
  destruct (prefix_law (prefix h base (fun _ => 0) (scrub_count st)) base (packet_byte inp)
    (copy_count st inp))
    as [written [beyond granted]].
  { intros i hi. split; [apply ready, dest | apply packet]; lia. }
  unfold preserves, apply_writes. fold base.
  split.
  - intros i hi. destruct (dest i hi) as [access [initial _]]. split.
    + now apply granted, ready.
    + rewrite written, zeroed, initial, bytes.
      destruct (i <? copy_count st inp), (i <? scrub_count st); reflexivity.
  - split.
    + intros q off. rewrite beyond; [apply outside |]; intros i hi; apply off;
        destruct (framing_ok inp); lia.
    + split.
      * intros j hj. rewrite beyond, outside; [exact (proj1 (packet j hj)) | |].
        all: intros i hi; destruct (framing_ok inp) eqn:framed; [|lia];
          apply apart; [exact framed |lia |exact hj].
      * split; [exact apart |]. intro rejected. unfold classifier_exit in rejected.
        destruct (framing_ok inp).
        -- destruct (header_ok inp), (length_ok inp), (checksum_ok inp); discriminate.
        -- assert (empty : copy_count st inp = 0) by lia. now rewrite empty, count.
Qed.

(* Location 1 in the [synchronous core](sync_core.v) denotes the selected
   destination byte. Project the byte from the same arena on every access.
   A caller write frames all distinct addresses, including every packet byte
   unless the caller reuses an alias after an overlap refusal. *)
Definition owner_write {B : Bank} (h : memory B) base len sig d i v :=
  if (i <? len) && (v <? 256) then
    let a := at_offset base i in
    match load h a with
    | None => None
    | Some old =>
        match eval_cmd sig (store_set 1 old []) d (CWrite 1 (VNat v)) with
        | Some (VUnit, ExitNormal, _, _, _) => Some (put h a v)
        | _ => None
        end
    end
  else None.

Definition read_view {B : Bank} (h : memory B) base sig d view n i :=
  if i <? n then
    match load h (at_offset base (4 + i)) with
    | None => None
    | Some byte =>
        match eval_cmd sig (store_set 1 byte []) d (CReadView view) with
        | Some (VNat v, ExitNormal, _, _, _) => Some v
        | _ => None
        end
    end
  else None.

Definition reuse {B : Bank} (after : memory B) arena inp d :=
  forall sig i v, i < pi_dst_len inp -> v < 256 ->
  let a := at_offset (start arena (pi_destination inp)) i in
  exists next,
    owner_write after (start arena (pi_destination inp)) (pi_dst_len inp) sig d i v = Some next /\
    load next a = Some v /\
    (forall q, q <> a -> load next q = load after q) /\
    (forall j, j < pi_pkt_len inp ->
      let p := at_offset (start arena (pi_packet inp)) j in
      framing_ok inp = true \/ p <> a -> load next p = Some (packet_byte inp j)) /\
    (forall q, writable after q -> writable next q).

Lemma owner_reuse {B : Bank} (h after : memory B) arena inp before st d :
  preserves h after arena inp before st ->
  Caller.reusable d -> reuse after arena inp d.
Proof.
  intros [dst [_ [pkt [apart _]]]] [_ [_ [_ [_ owner]]]] sig i v hi hv.
  destruct (dst i hi) as [access initial].
  destruct (byte_law B _ _ _ access hv) as [same [other keep]].
  destruct (owner sig (store_set 1 (destination_byte_after_execution st inp before i) []) v)
    as [write _].
  exists (put after (at_offset (start arena (pi_destination inp)) i) v).
  split.
  { unfold owner_write. rewrite (proj2 (Nat.ltb_lt _ _) hi), (proj2 (Nat.ltb_lt _ _) hv).
    cbn [andb]. now rewrite initial, write. }
  split; [exact same |]. split; [exact other |]. split; [|exact keep].
  intros j hj p [framed | distinct]; rewrite other; try now apply pkt.
  - now apply apart.
  - exact distinct.
Qed.

Definition resume {B : Bank} (after : memory B) arena inp :=
  let base := start arena (pi_destination inp) in
  let '(view, _, d) := Caller.resources (classifier_exit inp) in
  match classifier_exit inp with
  | ExitAccepted n =>
      (forall sig i,
        read_view after base sig d view n i =
          (if i <? n then Some (packet_byte inp (4 + i)) else None) /\
        read_view after base sig Caller.restored view n i = None) /\
      (forall sig i v, owner_write after base (pi_dst_len inp) sig d i v = None) /\
      (forall sig slot,
        eval_cmd sig slot d (CCloseLoan 2) = Some (VUnit, ExitNormal, slot, Caller.restored, eff_empty) /\
        eval_cmd sig slot Caller.restored (CCloseLoan 2) = None) /\
      reuse after arena inp Caller.restored
  | _ => reuse after arena inp d
  end.

Lemma resume_caller {B : Bank} (h after : memory B) arena inp before st :
  preserves h after arena inp before st -> Caller.continuation st inp before ->
  resume after arena inp.
Proof.
  intros preserved [_ [_ actions]]. unfold resume, Caller.caller_actions in *.
  destruct (classifier_exit inp) as [| | | |n].
  1-4: apply (owner_reuse _ _ _ _ _ _ _ preserved); exact (proj2 (proj2 actions)).
  destruct actions as [_ [_ [bound [_ [reads [loan reusable]]]]]].
  split.
  - intros sig i. specialize (reads i).
    unfold read_view, Caller.read_payload in *.
    destruct (i <? n) eqn:inside; [|now split].
    apply Nat.ltb_lt in inside.
    rewrite (proj2 (proj1 preserved (4 + i) (ltac:(lia)))).
    destruct (proj2 reads sig [] 0) as [read _].
    destruct (loan sig (store_set 1 (destination_byte_after_execution st inp before (4 + i)) []) 0)
      as [_ [_ [_ [_ stale]]]].
    now rewrite read, stale.
  - split.
    + intros sig i v. unfold owner_write.
      destruct ((i <? pi_dst_len inp) && (v <? 256)); [|reflexivity].
      destruct (load after (at_offset (start arena (pi_destination inp)) i)) as [old|]; [|reflexivity].
      now rewrite (proj1 (loan sig (store_set 1 old []) v)).
    + split; [|exact (owner_reuse _ _ _ _ _ _ _ preserved reusable)].
      intros sig slot. destruct (loan sig slot 0) as [_ [_ [close [twice _]]]]. now split.
Qed.

Definition restores m :=
  forall (B : Bank) (h : memory B) arena size inp before,
  initialized h arena size inp before ->
  let st := eval_authored_core m inp in
  let after := apply_writes h (start arena (pi_destination inp)) st inp in
  preserves h after arena inp before st /\
  Caller.continuation st inp before /\ resume after arena inp.

Theorem resource_restoration m :
  erase_proof_steps (core_steps m) = canonical_runtime_steps -> restores m.
Proof.
  intros canonical B h arena size inp before entry.
  pose proof (arena_preservation m h arena size inp before canonical entry) as kept.
  pose proof (Caller.authored_caller_restoration m inp before canonical) as caller.
  split; [exact kept |]. split; [exact caller |].
  exact (resume_caller _ _ _ _ _ _ kept caller).
Qed.

(* Concrete controls put the packet at offset sixteen or at the last
   destination byte. The overlapping byte has one initial value. *)
Definition example_bank : Bank.
Proof.
  refine {| memory := N -> option nat;
            load := fun h a => h a;
            writable := fun h a => h a <> None;
            put := fun h a v q => if N.eqb q a then Some v else h q |}.
  intros h a v _ _. rewrite N.eqb_refl. split; [reflexivity |]. split.
  - intros q ne. now rewrite (proj2 (N.eqb_neq _ _) ne).
  - intros q known. destruct (N.eqb q a); [discriminate |exact known].
Defined.

Definition example_input := disjoint_packet_case 9 6 [86; 2; 107; 1; 120; 75].
Definition overlap := mkPacketInput (Layout.span 0 0 9)%N (Layout.span 8 8 4)%N [203; 0; 90; 1].
Definition example_memory (inp : PacketInput) : memory example_bank :=
  let base := Layout.cursor (pi_packet inp) in
  fun a => if (a <? base)%N then Some 203 else Some (packet_byte inp (N.to_nat (a - base))).
Definition example_after inp :=
  apply_writes (example_memory inp) 0%N (eval_steps inp init_exec_state canonical_runtime_steps) inp.

Lemma example_initialized :
  initialized (example_memory example_input) 0%N 22%N example_input (fun _ => 203) /\
  initialized (example_memory overlap) 0%N 22%N overlap (fun _ => 203).
Proof.
  split; (split; [split; easy |]); (split; [split; easy |]); split; intros i hi.
  1,3: change (i < 9) in hi;
    do 9 (destruct i as [|i]; [repeat split; first [discriminate | lia] |]); lia.
  all: vm_compute in hi; do 4 (destruct i as [|i]; [split; [reflexivity | vm_compute; lia] |]); try lia.
  do 2 (destruct i as [|i]; [split; [reflexivity | vm_compute; lia] |]). lia.
Qed.

Theorem resource_controls :
  let sig := mkSigma [] in
  let read := fun h d n i => @read_view example_bank h 0%N sig d (VReturnedView 2 1) n i in
  let write := fun h d i v => @owner_write example_bank h 0%N 9 sig d i v in
  let accepted := example_after example_input in
  let empty := example_after (disjoint_packet_case 9 4 [86; 0; 90; 1]) in
  let rejected := example_after (disjoint_packet_case 9 6 [86; 2; 106; 1; 120; 75]) in
  (initialized (example_memory example_input) 0%N 22%N example_input (fun _ => 203) /\
   initialized (example_memory overlap) 0%N 22%N overlap (fun _ => 203)) /\
  classifier_exit overlap = ExitFramingShort /\
  example_after overlap = example_memory overlap /\
  read accepted Caller.returned 2 0 = Some 120 /\
  read accepted Caller.returned 2 2 = None /\
  read accepted Caller.restored 2 0 = None /\
  read empty Caller.returned 0 0 = None /\
  write accepted Caller.returned 4 99 = None /\
  write empty Caller.returned 4 99 = None /\
  write accepted Caller.restored 9 99 = None /\
  write accepted Caller.restored 4 256 = None /\
  option_map (fun next => load next 4%N) (write empty Caller.restored 4 99) = Some (Some 99) /\
  option_map (fun next => map (load next) [4; 5; 7; 8; 20]%N)
    (write accepted Caller.restored 4 99) = Some (map Some [99; 75; 0; 203; 120]) /\
  option_map (fun next => map (load next) [4; 5; 7; 8; 20]%N)
    (write rejected Caller.restored 4 99) = Some (map Some [99; 0; 0; 203; 120]).
Proof. split; [exact example_initialized |]. vm_compute. repeat split; reflexivity. Qed.

End PacketResources.
