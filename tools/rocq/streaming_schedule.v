(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import streaming_checksum.

(* A [schedule](../toolchain/streaming_schedule.py) has two address spaces.
   Input ranges address bytes. Worker ranges address summary and output slots. *)
Module StreamingSchedule.
Import ListNotations StreamingChecksumModel.

Definition span := (N * N)%type.
Definition addresses (r : span) := seq (N.to_nat (fst r)) (N.to_nat (snd r)).
Definition slots rs := concat (map addresses rs).
Fixpoint tiles (base stop : N) (rs : list span) :=
  match rs with
  | [] => N.eqb base stop
  | (at', n) :: rest => N.eqb at' base && tiles (at' + n) stop rest
  end.

Lemma tiling rs base stop :
  tiles base stop rs = true ->
  (base <= stop)%N /\ slots rs = seq (N.to_nat base) (N.to_nat (stop - base)).
Proof.
  revert base. induction rs as [|[start n] rs IH]; intros base H.
  - apply N.eqb_eq in H. subst. rewrite N.sub_diag. split; [lia|reflexivity].
  - cbn [tiles] in H. apply andb_true_iff in H as [E H].
    apply N.eqb_eq in E. subst start. specialize (IH _ H) as [bound cover].
    split; [lia|]. change (addresses (base, n) ++ slots rs = seq (N.to_nat base) (N.to_nat (stop - base))).
    rewrite cover. unfold addresses. cbn [fst snd].
    rewrite N2Nat.inj_add, <- seq_app. f_equal. lia.
Qed.

Theorem ownership rs limit : tiles 0 limit rs = true ->
  slots rs = seq 0 (N.to_nat limit) /\ NoDup (slots rs) /\
  (forall i, In i (slots rs) <-> i < N.to_nat limit).
Proof.
  intro H. rewrite (proj2 (tiling _ _ _ H)), N.sub_0_r. cbn [N.to_nat].
  split; [reflexivity|]. split; [apply seq_NoDup|]. intro i. rewrite in_seq. lia.
Qed.

Definition read {A : Type} (d : A) (xs : list A) (r : span) :=
  map (fun i => nth i xs d) (addresses r).

Lemma read_all {A : Type} (d : A) (xs : list A) :
    map (fun i => nth i xs d) (seq 0 (length xs)) = xs.
Proof.
  induction xs as [|x xs IH]; [reflexivity|].
  cbn [length seq map]. rewrite <- seq_shift, map_map. now f_equal.
Qed.

Lemma partition {A : Type} (d : A) (xs : list A) rs :
    tiles 0 (N.of_nat (length xs)) rs = true ->
    concat (map (read d xs) rs) = xs.
Proof.
  intro H. unfold read.
  assert (E : forall sub, concat (map (fun r => map (fun i => nth i xs d) (addresses r)) sub)
    = map (fun i => nth i xs d) (slots sub)).
  { induction sub; [reflexivity|]. unfold slots in *. cbn [map concat].
    now rewrite map_app, IHsub. }
  rewrite E.
  change (map (fun i => nth i xs d) (slots rs) = xs).
  now rewrite (proj1 (ownership _ _ H)), Nat2N.id, read_all.
Qed.

Lemma extents {A : Type} (d : A) (xs : list A) rs :
    map (fun ys => N.of_nat (length ys)) (map (read d xs) rs) = map snd rs.
Proof.
  rewrite map_map. apply map_ext. intro r. unfold read, addresses.
  now rewrite length_map, length_seq, N2Nat.id.
Qed.

(* Each worker reduces the pairs it stored in its own interval. The coordinator
   supplies one incoming byte per worker. The second phase uses only those
   incoming bytes and the retained pairs. *)
Definition summaries parts := map (fun xs => summarize xs identity) parts.
Definition total parts := fold_left compose (summaries parts) identity.

Lemma accumulate parts p s : (advance p s < 256)%N ->
    advance (fold_left compose (summaries parts) p) s =
    update (advance p s) (concat parts).
Proof.
  revert p. induction parts as [|xs parts IH]; intros p bound; [reflexivity|].
  change (advance (fold_left compose (summaries parts) (compose p (summarize xs identity))) s =
          update (advance p s) (xs ++ concat parts)).
  rewrite IH by apply advance_byte. rewrite advance_compose, chunk_correct by assumption.
  now rewrite update_app.
Qed.

Theorem carry parts s : (s < 256)%N ->
    advance (total parts) s = update s (concat parts).
Proof.
  intro bound. unfold total. rewrite accumulate by apply advance_byte.
  now rewrite advance_identity.
Qed.

Fixpoint emit (s : N) (pairs : list summary) :=
  match pairs with
  | [] => []
  | p :: tail => advance p s :: emit (advance p s) tail
  end.

Lemma local_scan parts s : (s < 256)%N ->
    emit s (summaries parts) = sequential s parts.
Proof.
  revert s. induction parts as [|xs parts IH]; intros s bound; [reflexivity|].
  cbn [summaries map emit sequential]. rewrite IH by apply advance_byte.
  now rewrite chunk_correct.
Qed.

Fixpoint distribute (s : N) (groups : list (list (list N))) : list N * N :=
  match groups with
  | [] => ([], s)
  | parts :: rest =>
      let more := distribute (advance (total parts) s) rest in
      (emit s (summaries parts) ++ fst more, snd more)
  end.

Theorem parallel groups s : (s < 256)%N ->
    distribute s groups = (sequential s (concat groups), update s (concat (concat groups))).
Proof.
  revert s. induction groups as [|parts rest IH]; intros s bound; [reflexivity|].
  cbn [distribute concat]. rewrite IH by apply advance_byte.
  rewrite local_scan, carry by assumption. cbn [fst snd].
  now rewrite sequential_app, concat_app, update_app.
Qed.

Record plan := Plan {
  input : list span;
  workers : list span;
  reductions : list nat;
  scans : list nat
}.

(* A successful phase reports the joined worker identities in collection
   order, including the caller's own job. Completion order is unrestricted. *)
Definition ids p := seq 0 (length (workers p)).
Definition joined (actual expected : list nat) :=
  if list_eq_dec Nat.eq_dec actual expected then true else false.

Definition accepts bytes widths p :=
  tiles 0 bytes (input p) &&
  (if list_eq_dec N.eq_dec (map snd (input p)) widths then true else false) &&
  tiles 0 (N.of_nat (length (input p))) (workers p) &&
  negb (Nat.eqb (length (workers p)) 0) &&
  joined (reductions p) (ids p) && joined (scans p) (ids p).

Theorem barriers bytes widths p : accepts bytes widths p = true ->
    workers p <> [] /\ reductions p = ids p /\ scans p = ids p /\ NoDup (ids p).
Proof.
  unfold accepts, joined. repeat rewrite andb_true_iff.
  destruct (list_eq_dec Nat.eq_dec (reductions p) (ids p)),
           (list_eq_dec Nat.eq_dec (scans p) (ids p)); try intuition discriminate.
  intros [[[_ nonempty] _] _]. repeat split; auto.
  - intro E. now rewrite E in nonempty.
  - apply seq_NoDup.
Qed.

Theorem layout bytes widths p : accepts bytes widths p = true ->
   slots (input p) = seq 0 (N.to_nat bytes) /\ NoDup (slots (input p)) /\
   slots (workers p) = seq 0 (length widths) /\ NoDup (slots (workers p)).
Proof.
  unfold accepts. repeat rewrite andb_true_iff.
  destruct (list_eq_dec N.eq_dec (map snd (input p)) widths) as [<-|]; [|intuition discriminate].
  intros [[[[[B _] W] _] _] _]. rewrite length_map.
  destruct (ownership _ _ B) as [A [D _]]. destruct (ownership _ _ W) as [E [F _]].
  rewrite Nat2N.id in E. auto.
Qed.

Definition run xs widths p s :=
  if accepts (N.of_nat (length xs)) widths p then
    let parts := map (read 0%N xs) (input p) in
    Some (distribute s (map (read [] parts) (workers p)))
  else None.

Theorem complete xs widths p s : (s < 256)%N ->
    accepts (N.of_nat (length xs)) widths p = true ->
    let parts := map (read 0%N xs) (input p) in
    concat parts = xs /\ map (fun ys => N.of_nat (length ys)) parts = widths /\
    run xs widths p s = Some (sequential s parts, update s xs).
Proof.
  intros bound ok parts. unfold run. rewrite ok.
  unfold accepts in ok. repeat rewrite andb_true_iff in ok.
  destruct (list_eq_dec N.eq_dec (map snd (input p)) widths) as [<-|]; [|intuition discriminate].
  destruct ok as [[[[[B _] W] _] _] _].
  split; [now apply partition|]. split; [apply extents|].
  assert (work : tiles 0 (N.of_nat (length parts)) (workers p) = true).
  { unfold parts. now rewrite length_map. }
  rewrite parallel by exact bound. fold parts. rewrite (partition [] parts _ work).
  unfold parts. now rewrite (partition 0%N xs _ B).
Qed.

Theorem no_partial_result xs widths p s :
    reductions p <> ids p \/ scans p <> ids p -> run xs widths p s = None.
Proof.
  intro incomplete. unfold run. destruct (accepts _ _ _) eqn:H; [|reflexivity].
  destruct (barriers _ _ _ H) as [_ [A [B _]]]. tauto.
Qed.

Inductive route := Auto | Scalar | Threaded.
Definition choose request available :=
  match request, available with
  | Scalar, _ | Auto, false => Some Scalar
  | Auto, true | Threaded, true => Some Threaded
  | Threaded, false => None
  end.

Definition dispatch request available xs widths p s :=
  match choose request available with
  | Some Scalar =>
      let parts := map (read 0%N xs) (input p) in
      Some (sequential s parts, fold_left update parts s)
  | Some Threaded => run xs widths p s
  | _ => None
  end.

Theorem routes xs widths p s :
  (s < 256)%N -> accepts (N.of_nat (length xs)) widths p = true ->
  let answer := Some (sequential s (map (read 0%N xs) (input p)), update s xs) in
  dispatch Auto true xs widths p s = answer /\
  dispatch Threaded true xs widths p s = answer /\
  dispatch Auto false xs widths p s = answer /\
  (forall f, dispatch Scalar f xs widths p s = answer) /\
  dispatch Threaded false xs widths p s = None.
Proof.
  intros bound ok answer. destruct (complete xs widths p s bound ok) as [B [_ P]].
  cbn [dispatch choose]. rewrite update_partition, B. repeat split; auto.
Qed.

(* A worker earns its bit only for the right phase and identity. A worker
   that did not start has a false bit. The caller collects all slots. *)
Fixpoint mask (bits : list bool) :=
  match bits with
  | [] => 0
  | b :: rest => (if b then 1 else 0) + 2 * mask rest
  end.

Fixpoint collected (i : nat) (bits : list bool) :=
  match bits with
  | [] => []
  | b :: rest => if b then i :: collected (S i) rest else collected (S i) rest
  end.

Lemma collected_size i bits : length (collected i bits) <= length bits.
Proof.
  revert i. induction bits as [|b bits IH]; intro i; [reflexivity|].
  specialize (IH (S i)). destruct b; cbn [collected length]; lia.
Qed.

Theorem full_mask i bits : mask bits + 1 = 2 ^ length bits <->
    collected i bits = seq i (length bits).
Proof.
  revert i. induction bits as [|b bits IH]; intro i; [easy|].
  specialize (IH (S i)). destruct b; cbn [mask collected length seq Nat.pow].
  - split; intro E.
    + f_equal. apply IH. lia.
    + inversion E. apply IH in H0. lia.
  - split; intro E; [lia|]. pose proof (collected_size (S i) bits) as L.
    rewrite E, length_cons, length_seq in L. lia.
Qed.

Definition observed p up down :=
  Plan (input p) (workers p) (collected 0 up) (collected 0 down).

Theorem publication xs widths p s up down :
    accepts (N.of_nat (length xs)) widths p = true ->
    length up = length (workers p) -> length down = length (workers p) ->
    let full := 2 ^ length (workers p) in
    run xs widths (observed p up down) s =
      if Nat.eqb (mask up + 1) full && Nat.eqb (mask down + 1) full
      then run xs widths p s else None.
Proof.
  intros ok U D full.
  pose proof (full_mask 0 up) as A. pose proof (full_mask 0 down) as B.
  rewrite U in A. rewrite D in B. unfold full.
  destruct (_ && _) eqn:E.
  - apply andb_true_iff in E as [X Y].
    apply Nat.eqb_eq in X,Y. apply A in X. apply B in Y.
    destruct (barriers _ _ _ ok) as [_ [R [S _]]].
    unfold observed. rewrite X,Y. unfold ids in R,S. rewrite <- R at 1. rewrite <- S.
    reflexivity.
  - apply no_partial_result. apply andb_false_iff in E.
    destruct E as [H|H]; apply Nat.eqb_neq in H.
    + left. intro L. apply H. now apply A.
    + right. intro L. apply H. now apply B.
Qed.

End StreamingSchedule.
