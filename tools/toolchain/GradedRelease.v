(* SPDX-License-Identifier: Apache-2.0 *)
(* Consumers of the [graded declarations](graded_lowering_erasure.py) and
   [ordered exchange](GradedExchange.v) in the same replay. *)
From Stdlib Require Import List ZArith Lia.
Require Import graded_cbv_span_carrier graded_cbv graded_cbv_span graded_cbv_erasure
  ExchangeWords ExchangeBinding graded_core graded_core_erasure.
Require ExactLoweringErasure BoundedLoweringErasure DemandExactUse DemandBoundedUse.
Import ListNotations GradedCbv GradedCbvSpan GradedCbvErasure
  HoldFast_GradedExchange GradedExchange GradedByte GradedCoreErasure.

Module GradedRelease.
Module E := ExactLoweringErasure.HoldFast_ExactLoweringErasure.
Module B := BoundedLoweringErasure.HoldFast_BoundedLoweringErasure.
Module C := GradedCore.

(* The samples supplied to the constructor may differ from the ones
   passed to the callback. The consumer must receive the latter. *)
Theorem exact_callback n (erased kept : E.holdfast_Vec nat (n + n)) :
  E.holdfast_d12_BuildAndEraseExtent n erased
    (E.holdfast_d8_TypeOnlyIndexField n kept) = kept.
Proof.
  rewrite E.holdfast_erased_TypeOnlyIndexField_correspondence,
          E.holdfast_erased_BuildAndEraseExtent_correspondence. reflexivity.
Qed.

Theorem bounded_callback n (erased kept : B.holdfast_Vec nat (n + n)) :
  B.holdfast_d12_BuildAndEraseExtentBound n erased
    (B.holdfast_d8_BoundedTypeOnlyIndex n kept) = kept.
Proof.
  rewrite B.holdfast_erased_BoundedTypeOnlyIndex_correspondence,
          B.holdfast_erased_BuildAndEraseExtentBound_correspondence. reflexivity.
Qed.

Theorem promote q r n :
  E.holdfast_d2_Box_Value nat (q + r) (E.holdfast_d11_PromAddExact q r n) = n /\
  B.holdfast_d2_Box_Value nat (q + r) (B.holdfast_d11_PromAddBound q r n) = n.
Proof.
  rewrite E.holdfast_erased_PromAddExact_correspondence,
          B.holdfast_erased_PromAddBound_correspondence. split; reflexivity.
Qed.

Definition project mode first ignored last :=
  match mode with
  | ExactMode =>
      let x := E.holdfast_d2_Box_Value nat 2 (E.holdfast_d10_ReturnExactBox first) in
      let doubled := E.holdfast_d9_OpenZeroBox (E.holdfast_d1_Box_ctor nat 0 ignored) x in
      let index := (ignored, (ignored, tt)) in
      let pair := E.holdfast_d12_BuildAndEraseExtent 1 index
        (E.holdfast_d8_TypeOnlyIndexField 1 (doubled, (last, tt))) in
      fst pair + fst (snd pair)
  | BoundMode =>
      let x := B.holdfast_d2_Box_Value nat 3 (B.holdfast_d10_ReturnBoundedBox first) in
      let doubled := B.holdfast_d9_BoundedZeroBox (B.holdfast_d1_Box_ctor nat 0 ignored) x in
      let index := (ignored, (ignored, tt)) in
      let pair := B.holdfast_d12_BuildAndEraseExtentBound 1 index
        (B.holdfast_d8_BoundedTypeOnlyIndex 1 (doubled, (last, tt))) in
      fst pair + fst (snd pair)
  end.

Theorem project_erases mode first ignored last :
  project mode first ignored last = holdfast_erased_ExactUse first last /\
  project mode first ignored last =
    match mode with
    | ExactMode => E.holdfast_d7_ExactZeroBinder ignored first + last
    | BoundMode => B.holdfast_d7_BoundedZeroBinder ignored first + last
    end.
Proof.
  destruct mode; unfold project.
  - rewrite exact_callback, E.holdfast_erased_ReturnExactBox_correspondence,
      E.holdfast_erased_OpenZeroBox_correspondence,
      E.holdfast_erased_ExactZeroBinder_correspondence. split; reflexivity.
  - rewrite bounded_callback, B.holdfast_erased_ReturnBoundedBox_correspondence,
      B.holdfast_erased_BoundedZeroBox_correspondence,
      B.holdfast_erased_BoundedZeroBinder_correspondence. split; reflexivity.
Qed.

(* The closed terms below come directly from the source checker. The middle
   argument is the value of an already evaluated exchange. *)
Theorem checked_application a b c :
  let apply3 := fun D (fn : C.cterm D) =>
    C.CApp (C.CApp (C.CApp fn (C.CNatVal (C.CIdxLit a))) (C.CNatVal (C.CIdxLit b)))
      (C.CNatVal (C.CIdxLit c)) in
  let te := apply3 _ DemandExactUse.source_closed_term_1 in
  let tb := apply3 _ DemandBoundedUse.source_closed_term_1 in
  eval_cterm 4 [] te = Some (RNat (holdfast_d0_ExactUse a b c)) /\
  eval_cterm 4 [] tb = Some (RNat (holdfast_d1_BoundedUse a b c)) /\
  eval_ecterm 4 [] (erase_cterm [] te) = Some (EVNat (project ExactMode a b c)) /\
  eval_ecterm 4 [] (erase_cterm [] tb) = Some (EVNat (project BoundMode a b c)).
Proof. repeat split; reflexivity. Qed.

Definition body_names (entry : observation span_event) :=
  match entry with BodyRead n => [n] | _ => [] end.

(* Open rows are in de Bruijn order. The body runs only on success. *)
Theorem body_demand mode s x y z test :
  ready s ->
  let reads := flat_map body_names (trace (run mode s x y z test)) in
  let row := map (count_occ Nat.eq_dec reads) [3; 2; 1] in
  if holdfast_int_eq 0 x test then reads = []
  else
    DemandExactUse.source_reports =
      [C.Ok [row; [0; 0; 0]; [0; 0; 0]; [0; 0]; [0]; []]] /\
    DemandBoundedUse.source_reports =
      [C.Ok [row; [0; 0; 0]; [0; 0; 0]; [0; 0]; [0]; []]].
Proof.
  intro valid. rewrite ordered_trace by exact valid. unfold expected.
  destruct (holdfast_int_eq 0 x test); [reflexivity |].
  split; [exact DemandExactUse.source_rows_match | exact DemandBoundedUse.source_rows_match].
Qed.

Local Abbreviation read := (holdfast_int_to_nat 0).
Local Abbreviation word := (W.unsigned 4).
Definition bank := Z -> option nat.
Definition at_byte (cursor : Z) := (cursor + 1)%Z.
Definition put (m : bank) (cursor : Z) (v : nat) : bank :=
  fun p => if Z.eqb p (at_byte cursor) then Some v else m p.

(* The backing cursor and logical base need not coincide. Unknown bytes
   outside the owner may stay uninitialized. *)
Definition represents (limit cursor : Z) (s : byte_span) (m : bank) :=
  let len := word (holdfast_Span_Length _ s) in
  ready s /\ (4 <= len /\ 0 <= cursor /\ cursor + len <= limit /\ limit <= 2 ^ 36 /\
              word (holdfast_Span_Base _ s) + len <= 2 ^ 64)%Z /\
  forall i, (word i < len)%Z ->
    m (cursor + word i)%Z = Some (read (span_read s i)).

Lemma load_put m cursor value : put m cursor value (at_byte cursor) = Some value.
Proof. unfold put. now rewrite Z.eqb_refl. Qed.

Lemma load_prior limit cursor s m :
  represents limit cursor s m -> m (at_byte cursor) = Some (read (prior s)).
Proof.
  intros [_ [[extent _] bytes]]. apply (bytes (at_index 1)).
  change (1 < word (holdfast_Span_Length _ s))%Z. lia.
Qed.

Theorem store_preserves limit cursor s m value :
  represents limit cursor s m ->
  represents limit cursor (write s value) (put m cursor (read value)).
Proof.
  intros [valid [bounds bytes]]. split; [exact valid |]. split; [exact bounds |].
  intros i inside. unfold put, at_byte.
  destruct (holdfast_int_eq 4 (at_index 1) i) eqn:eq.
  - apply holdfast_int_eq_true in eq. subst i.
    change (word (at_index 1)) with 1%Z. rewrite Z.eqb_refl.
    unfold write, span_read, span_write. now rewrite holdfast_Span_Read_write_same.
  - assert (ne : holdfast_int_ne 4 (at_index 1) i = true).
    { unfold holdfast_int_ne. now rewrite eq. }
    pose proof (W.ne _ _ _ ne) as distinct.
    change (1 <> word i)%Z in distinct.
    rewrite (proj2 (Z.eqb_neq (cursor + word i) (cursor + 1)) ltac:(lia)).
    unfold write, span_read, span_write. rewrite holdfast_Span_Read_write_other_ne by exact ne.
    apply bytes. exact inside.
Qed.

Lemma byte_test x stop : Nat.eqb (read x) (read stop) = holdfast_int_eq 0 x stop.
Proof.
  destruct (holdfast_int_eq 0 x stop) eqn:H.
  - apply holdfast_int_eq_true in H. subst. apply Nat.eqb_refl.
  - apply Nat.eqb_neq. intro same. apply (W.ne 0 x stop).
    + unfold holdfast_int_ne. now rewrite H.
    + now rewrite <- !byte_value, same.
Qed.

(* Each exchange reads before writing. A missing input stops the represented
   call. The two sums reduce separately, as in the byte implementation. *)
Definition sequence (m : bank) cursor x y z stop :
    option (execution bank (Z * nat)) :=
  let addr := at_byte cursor in
  match m addr with
  | None => None
  | Some first =>
      let m1 := put m cursor x in
      match m1 addr with
      | None => None
      | Some _ =>
          let m2 := put m1 cursor y in
          if Nat.eqb x stop then
            Some {| final_state := m2; trace := [(addr,x); (addr,y)]; result := Failed 1 |}
          else
            match m2 addr with
            | None => None
            | Some last =>
                Some {| final_state := put m2 cursor z; trace := [(addr,x); (addr,y); (addr,z)];
                        result := Returned (((first + first) mod 256 + last) mod 256) |}
            end
      end
  end.

Definition writes cursor (entry : observation span_event) : list (Z * nat) :=
  match entry with
  | ArgumentEvent (ElementWritten i v) => [((cursor + word i)%Z, read v)]
  | _ => []
  end.

Theorem represented_sequence mode limit cursor s m x y z stop :
  represents limit cursor s m ->
  let erased := run mode s x y z stop in
  exists observed,
    sequence m cursor (read x) (read y) (read z) (read stop) = Some observed /\
    represents limit cursor (holdfast_d11_Sequence_post_dst s x y z stop) (final_state observed) /\
    trace observed = flat_map (writes cursor) (trace erased) /\
    result observed = observe (holdfast_d11_Sequence s x y z stop) /\
    result observed = (if holdfast_int_eq 0 x stop then Failed 1
                       else Returned (project mode (read (prior s)) (read x) (read y) mod 256)) /\
    (forall p, p <> at_byte cursor -> final_state observed p = m p).
Proof.
  intro H. cbv zeta. pose proof (proj1 H) as valid.
  rewrite (emitted_writes mode) by exact valid.
  rewrite (erased_result mode) by exact valid.
  rewrite ordered_trace by exact valid. unfold sequence, expected.
  rewrite (load_prior _ _ _ _ H), !load_put, byte_test, (proj1 (project_erases _ _ _ _)).
  destruct (holdfast_int_eq 0 x stop).
  - eexists. split; [reflexivity |]. split.
    + do 2 apply store_preserves. exact H.
    + split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
      intros p apart. cbn [final_state]. unfold put. now rewrite (proj2 (Z.eqb_neq _ _) apart).
  - rewrite Nat.Div0.add_mod_idemp_l.
    eexists. split; [reflexivity |]. split.
    + do 3 apply store_preserves. exact H.
    + split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
      intros p apart. cbn [final_state]. unfold put. now rewrite (proj2 (Z.eqb_neq _ _) apart).
Qed.

(* Reusing the owner is permitted even after cancellation. The next call's
   result must be computed from the preceding call's final memory. *)
Record request := call { first : span_byte; middle : span_byte; last : span_byte; stop : span_byte }.
Definition events_and_results := list (list (Z * nat) * outcome).

Fixpoint replay (cursor : Z) (m : bank) (requests : list request) :
    option (bank * events_and_results) :=
  match requests with
  | [] => Some (m, [])
  | call x y z test :: rest =>
      match sequence m cursor (read x) (read y) (read z) (read test) with
      | None => None
      | Some observed =>
          match replay cursor (final_state observed) rest with
          | None => None
          | Some (after, history) =>
              Some (after, (trace observed, result observed) :: history)
          end
      end
  end.

Fixpoint source mode cursor s (requests : list request) : byte_span * events_and_results :=
  match requests with
  | [] => (s, [])
  | call x y z test :: rest =>
      let '(after, history) := source mode cursor (holdfast_d11_Sequence_post_dst s x y z test) rest in
      let stores := flat_map (writes cursor) (trace (run mode s x y z test)) in
      (after, (stores, observe (holdfast_d11_Sequence s x y z test)) :: history)
  end.

Theorem caller_reuse mode limit cursor s m requests :
  represents limit cursor s m ->
  exists after,
    replay cursor m requests = Some (after, snd (source mode cursor s requests)) /\
    represents limit cursor (fst (source mode cursor s requests)) after /\
    span_descriptor (fst (source mode cursor s requests)) = span_descriptor s /\
    (forall p, p <> at_byte cursor -> after p = m p).
Proof.
  revert s m. induction requests as [| [x y z test] rest IH]; intros s m entry.
  - exists m. split; [reflexivity |]. split; [exact entry |]. split; reflexivity.
  - destruct (represented_sequence mode limit cursor s m x y z test entry)
      as [one [ran [post [stores [outcome_ok [_ frame]]]]]].
    specialize (IH _ _ post). cbn [source replay].
    destruct (source mode cursor (holdfast_d11_Sequence_post_dst s x y z test) rest)
      as [s' history] eqn:tail.
    destruct IH as [after [replayed [represented [descriptors preserved]]]].
    exists after. rewrite ran, replayed, stores, outcome_ok.
    split; [reflexivity |]. split; [exact represented |]. split.
    + cbn [fst] in *. rewrite descriptors, (emitted_writes mode) by exact (proj1 entry).
      exact (proj1 (proj2 (erase_sequence mode s x y z test))).
    + intros p other. rewrite preserved, frame by exact other. reflexivity.
Qed.

Theorem valid_transfer limit cursor s m :
  represents limit cursor s m ->
  (0 <= at_byte cursor < limit /\ at_byte cursor + 2 <= limit /\
   word (holdfast_Span_Base _ s) + 1 < 2 ^ 64)%Z /\
  exists b, m (at_byte cursor) = Some b /\ b < 256.
Proof.
  intro entry. split.
  - destruct entry as [_ [bounds _]]. unfold at_byte. lia.
  - exists (read (prior s)). split; [eapply load_prior; eassumption | apply byte_bound].
Qed.

Theorem inhabited_entry : represents 6 1 empty_owner (fun _ => Some 0).
Proof.
  split; [reflexivity |]. split; [|intros; reflexivity].
  change (4 <= 4 /\ 0 <= 1 /\ 1 + 4 <= 6 /\ 6 <= 2 ^ 36 /\ 11 + 4 <= 2 ^ 64)%Z.
  lia.
Qed.

Theorem refused_entries limit cursor s m :
  ~ represents limit cursor (holdfast_Span_ReadOnly _ s) m /\
  (m (at_byte cursor) = None -> ~ represents limit cursor s m) /\
  ((limit < cursor + 4)%Z -> ~ represents limit cursor s m).
Proof.
  split.
  - intros [invalid _]. unfold ready, usable_slice, writable_span_range in invalid.
    rewrite Bool.andb_false_r in invalid. discriminate.
  - split.
    + intros missing entry. rewrite (load_prior _ _ _ _ entry) in missing. discriminate.
    + intros short [_ [bounds _]]. lia.
Qed.
End GradedRelease.
