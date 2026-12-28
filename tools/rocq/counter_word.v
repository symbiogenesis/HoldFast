(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool NArith.NArith Lia.
Require Import mutation_cell_laws.
Import ListNotations.

(* The [counter](../../docs/extensions/interior-mutability.md#cancellation-completion-and-reset)
   uses one scalar memory operation. The device, compiler and machine must still
   establish atomic execution, capability provenance and exclusion of aliases. *)
Module CounterWord.
Import MutationCellLaws.
Local Open Scope N_scope.

Definition Bytes := N -> option N.
Fixpoint load (width : nat) (p : N) (mem : Bytes) : option N :=
  match width with
  | O => Some 0
  | S k =>
      match mem p, load k (p + 1) mem with
      | Some b, Some hi => if b <? 256 then Some (b + 256 * hi) else None
      | _, _ => None
      end
  end.

Fixpoint store (width : nat) (p v : N) (mem : Bytes) : Bytes :=
  match width with
  | O => mem
  | S k => fun q =>
      if q =? p then Some (v mod 256) else store k (p + 1) (v / 256) mem q
  end.

Lemma load_ext width p (m n : Bytes) :
  (forall q, p <= q < p + N.of_nat width -> m q = n q) ->
  load width p m = load width p n.
Proof.
  revert p. induction width as [|k ih]; intros p same; [reflexivity|].
  cbn [load]. rewrite same by lia. rewrite ih by (intros; apply same; lia). reflexivity.
Qed.

Lemma roundtrip width p v m :
  v < 256 ^ N.of_nat width -> load width p (store width p v m) = Some v.
Proof.
  revert v p. induction width as [|k ih]; intros v p fits.
  - change (v < 1) in fits. replace v with 0 by lia. reflexivity.
  - cbn [load store]. rewrite N.eqb_refl.
    rewrite (load_ext k (p + 1) _ (store k (p + 1) (v / 256) m)).
    + rewrite ih.
      * rewrite (proj2 (N.ltb_lt _ _) (N.mod_lt v 256 ltac:(discriminate))).
        f_equal. pose proof (N.div_mod v 256 ltac:(discriminate)). lia.
      * rewrite Nat2N.inj_succ, N.pow_succ_r' in fits.
        apply N.Div0.div_lt_upper_bound. exact fits.
    + intros q away. destruct (N.eqb_spec q p); [lia|reflexivity].
Qed.

Lemma store_frame width p v m q :
  q < p \/ p + N.of_nat width <= q -> store width p v m q = m q.
Proof.
  revert p v. induction width as [|k ih]; intros p v away; [reflexivity|].
  cbn [store]. destruct (N.eqb_spec q p); [lia|]. apply ih. lia.
Qed.

(* Tags are indexed by the base of their eight-byte granule. The count
   occupies one entire granule. A tagged payload is outside the protocol. *)
Record Memory := memory { bytes : Bytes; tags : N -> bool }.
Record Access := access {
  base : N; cursor : N; top : N; limit : N;
  tagged : bool; unsealed : bool; can_load : bool; can_store : bool;
  normal_ram : bool; atomic_doubleword : bool
}.

Definition authorized d :=
  tagged d && unsealed d && can_load d && can_store d &&
  normal_ram d && atomic_doubleword d &&
  (base d <=? cursor d) && (cursor d + 8 <=? top d) &&
  (top d <=? limit d) && (cursor d mod 8 =? 0).

(* AMOADD.D x10, x11, (x10) with aq = rl = 0. The input capability
   describes x10, the amount x11, and the observation is returned in x10. *)
Definition opcode := 0x2f + 10 * 2^7 + 3 * 2^12 + 10 * 2^15 + 11 * 2^20.

Definition observe d m :=
  if authorized d && negb (tags m (cursor d))
  then load 8 (cursor d) (bytes m)
  else None.

Definition put d m v :=
  memory (store 8 (cursor d) v (bytes m))
    (fun q => if q =? cursor d then false else tags m q).

Definition execute d m word amount :=
  if (word =? opcode) && (amount <=? U64_MAX) then
    match observe d m with
    | None => None
    | Some old => Some (old, put d m ((old + amount) mod (U64_MAX + 1)))
    end
  else None.

Definition frame d m m' :=
  forall q, q < cursor d \/ cursor d + 8 <= q ->
    bytes m' q = bytes m q /\ tags m' q = tags m q.

Theorem access_required d m word amount old m' :
  execute d m word amount = Some (old, m') ->
  word = 0x00b5352f /\ amount <= U64_MAX /\
  tagged d = true /\ unsealed d = true /\ can_load d = true /\ can_store d = true /\
  normal_ram d = true /\ atomic_doubleword d = true /\
  base d <= cursor d /\ cursor d + 8 <= top d /\ top d <= limit d /\
  cursor d mod 8 = 0 /\ tags m (cursor d) = false /\
  load 8 (cursor d) (bytes m) = Some old.
Proof.
  unfold execute, observe, authorized.
  destruct ((_ =? _) && (_ <=? _)) eqn:encoding; [|discriminate].
  destruct (_ && negb _) eqn:authority; [|discriminate].
  destruct (load _ _ _) eqn:read; [|discriminate]. intro ok. inversion ok; subst.
  rewrite !andb_true_iff, N.eqb_eq, N.leb_le in encoding.
  rewrite !andb_true_iff, N.eqb_eq, !N.leb_le, negb_true_iff in authority.
  change 0x00b5352f with opcode. intuition.
Qed.

Theorem put_exact d m v :
  authorized d = true -> v <= U64_MAX ->
  observe d (put d m v) = Some v /\ frame d m (put d m v).
Proof.
  intros grant fits. split.
  - unfold observe, put. cbn [tags bytes]. rewrite grant, N.eqb_refl.
    apply roundtrip. change (v < 18446744073709551616). unfold U64_MAX in fits. lia.
  - intros q away. cbn [put bytes tags]. split.
    + apply store_frame. exact away.
    + destruct (N.eqb_spec q (cursor d)); [lia|reflexivity].
Qed.

Lemma observed_access d m old : observe d m = Some old -> authorized d = true.
Proof. unfold observe. destruct (authorized d); [reflexivity|discriminate]. Qed.

Theorem exact_add d m old amount :
  observe d m = Some old -> old + amount <= U64_MAX ->
  let m' := put d m (old + amount) in
  execute d m opcode amount = Some (old, m') /\
  observe d m' = Some (old + amount) /\ frame d m m'.
Proof.
  intros read bound m'. split.
  - unfold execute. rewrite N.eqb_refl, (proj2 (N.leb_le amount U64_MAX) ltac:(lia)).
    cbn [andb]. rewrite read, N.mod_small by lia. reflexivity.
  - apply put_exact; [eapply observed_access; eassumption|assumption].
Qed.

Definition represents d m cc := observe d m = Some (cc_committed cc).

(* Recover the exact operand from the unique outstanding request, deriving
   the nonwrapping addition from the existing [allowance invariant](mutation_cell_laws.v#count_cell_inv). *)
Theorem commit_refines d m cc h req tok rest next :
  count_cell_inv cc -> represents d m cc ->
  take_req req (cc_tokens cc) = Some (tok, rest) ->
  cc_commit_add cc h req = Some next ->
  ao_req tok = req /\ ao_cell tok = cc_id cc /\ ao_gen tok = cc_gen cc /\
  handle_valid cc h = true /\
  cc_committed next = cc_committed cc + ao_amount tok /\
  cc_tokens next = rest /\
  execute d m opcode (ao_amount tok) =
    Some (cc_committed cc, put d m (cc_committed next)) /\
  represents d (put d m (cc_committed next)) next /\
  frame d m (put d m (cc_committed next)) /\
  count_cell_inv next /\ cc_commit_add next h req = None.
Proof.
  intros inv read found ok.
  destruct (mut_count_cell_conserves_bound cc inv) as [_ [preserve _]].
  destruct (preserve h req next ok) as [safe [_ spent]].
  destruct inv as [bound [_ owned]].
  destruct (take_req_sound _ _ _ _ found) as [id [member [sum _]]].
  specialize (owned tok member).
  assert (fits : cc_committed cc + ao_amount tok <= U64_MAX) by lia.
  destruct (exact_add _ _ _ _ read fits) as [exec [observed kept]].
  unfold cc_commit_add in ok. rewrite found in ok.
  destruct (handle_valid cc h) eqn:live; [|discriminate].
  destruct (_ && _) eqn:auth; [|discriminate]. inversion ok; subst next.
  unfold represents. cbn [cc_committed cc_tokens]. intuition.
Qed.

Definition example := access 24 32 40 64 true true true true true true.
Definition empty_bank := memory (fun _ => None) (fun _ => false).
Definition seeded v := put example empty_bank v.

Example carries_across_seven_bytes :
  let m := seeded 0x00ffffffffffffff in
  let m' := put example m 0x0100000000000000 in
  execute example m 0x00b5352f 1 = Some (0x00ffffffffffffff, m') /\
  bytes m' 32 = Some 0 /\ bytes m' 39 = Some 1 /\ bytes m' 40 = None.
Proof. repeat split; reflexivity. Qed.

Example rejects_bad_footprints :
  let run d := execute d (seeded 0) opcode 1 in
  let odd := access 24 33 41 64 true true true true true true in
  execute odd (put odd empty_bank 0) opcode 1 = None /\
  run (access 24 32 39 64 true true true true true true) = None /\
  run (access 24 32 40 64 true true true false true true) = None /\
  run (access 24 32 40 64 true true true true false true) = None /\
  run (access 24 32 40 64 true true true true true false) = None /\
  execute example empty_bank opcode 1 = None /\
  execute example (memory (bytes (seeded 0)) (fun _ => true)) opcode 1 = None /\
  execute example (seeded 0) 0x00b5252f 1 = None /\
  execute example (seeded 0) 0x02b5352f 1 = None /\
  execute example (seeded 0) 0x04b5352f 1 = None /\
  execute example (seeded 0) 0x08b5352f 1 = None.
Proof. repeat split; reflexivity. Qed.

End CounterWord.
