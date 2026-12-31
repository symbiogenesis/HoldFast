(* SPDX-License-Identifier: Apache-2.0 *)

(* Interpret the [checked proof fragment](../rocq/minicic_core.v) in the
   [map support](MapKernel.v). The five dual replay inputs remain unchanged. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
Require Import MapKernel Provider Roster MapReference MapClaims minicic_core minicic_arithmetic MapCertificates.
Import ListNotations MiniCore.

Module MapBridge.

Fixpoint code (x : mnat) : nat :=
  match x with mz => 0 | ms y => S (code y) end.

(* The compact operations in the [translation table](map_binding.py)
   preserve the meaning of their source primitives for arbitrary inputs. *)
Fixpoint numeral (n : nat) : mnat :=
  match n with 0 => mz | S k => ms (numeral k) end.

Definition truth (b : mbool) : bool := match b with yes => true | no => false end.
Definition bit (b : bool) : mbool := if b then yes else no.

Theorem numeral_exact : forall n, code (numeral n) = n.
Proof. induction n; cbn; congruence. Qed.

Theorem code_exact : forall n, numeral (code n) = n.
Proof. induction n; cbn; congruence. Qed.

Theorem truth_exact :
  (forall b, bit (truth b) = b) /\ (forall b, truth (bit b) = b).
Proof. split; intros []; reflexivity. Qed.

Theorem unit_exact : (forall x : munit, x = mt) /\ (forall x : unit, x = tt).
Proof. split; intros []; reflexivity. Qed.

Definition pair_of (A B : Type) (p : mprod A B) : A * B :=
  match p with mpair _ _ x y => (x, y) end.

Theorem product_exact : forall (A B : Type) (p : mprod A B),
  mfst A B p = fst (pair_of A B p) /\
  msnd A B p = snd (pair_of A B p) /\
  mpair A B (fst (pair_of A B p)) (snd (pair_of A B p)) = p.
Proof. intros A B []; repeat split. Qed.

Theorem pair_exact : forall (A B : Type) (x : A) (y : B),
  pair_of A B (mpair A B x y) = (x, y).
Proof. reflexivity. Qed.

Theorem same_iff : forall (A : Type) (x y : A), same A x y <-> x = y.
Proof.
  intros A x y. split.
  - intro H. exact (H (fun z => x = z) eq_refl).
  - intros ->. apply same_refl.
Qed.

Theorem choose_exact : forall (A : Type) (b : mbool) (x y : A),
  choose A b x y = if truth b then x else y.
Proof. intros A []; reflexivity. Qed.

Theorem and_exact : forall x y, truth (holdfast_and x y) = andb (truth x) (truth y).
Proof. intros []; reflexivity. Qed.

Theorem not_exact : forall x, truth (holdfast_not x) = negb (truth x).
Proof. intros []; reflexivity. Qed.

Theorem add_exact : forall x y, code (madd x y) = Nat.add (code x) (code y).
Proof. induction x; intro y; cbn; [reflexivity | now rewrite IHx]. Qed.

Theorem leb_exact : forall x y, truth (mleb x y) = Nat.leb (code x) (code y).
Proof. induction x; destruct y; cbn; auto. Qed.

Theorem ltb_exact : forall x y, truth (mltb x y) = Nat.ltb (code x) (code y).
Proof. intros x y. apply (leb_exact (ms x) y). Qed.

Theorem eqb_exact : forall x y, truth (meqb x y) = Nat.eqb (code x) (code y).
Proof. induction x; destruct y; cbn; auto. Qed.

Theorem reify_add : forall x y, numeral (x + y) = madd (numeral x) (numeral y).
Proof.
  intros x y. rewrite <- (code_exact (madd _ _)), add_exact, !numeral_exact. reflexivity.
Qed.

Theorem reify_leb : forall x y, bit (Nat.leb x y) = mleb (numeral x) (numeral y).
Proof.
  intros x y. rewrite <- (proj1 truth_exact (mleb _ _)), leb_exact, !numeral_exact. reflexivity.
Qed.

Theorem reify_ltb : forall x y, bit (Nat.ltb x y) = mltb (numeral x) (numeral y).
Proof.
  intros x y. rewrite <- (proj1 truth_exact (mltb _ _)), ltb_exact, !numeral_exact. reflexivity.
Qed.

Theorem reify_eqb : forall x y, bit (Nat.eqb x y) = meqb (numeral x) (numeral y).
Proof.
  intros x y. rewrite <- (proj1 truth_exact (meqb _ _)), eqb_exact, !numeral_exact. reflexivity.
Qed.

(* A transparent alias carries its already resolved body. Recognition of
   declarations and resource limits belong to the [checker](minicic_checker.py). *)
Inductive kind := NumberKind | BitKind.
Inductive closed : kind -> Type :=
| Zero : closed NumberKind
| Next : closed NumberKind -> closed NumberKind
| Alias : closed NumberKind -> closed NumberKind
| Add : closed NumberKind -> closed NumberKind -> closed NumberKind
| Le : closed NumberKind -> closed NumberKind -> closed BitKind
| Lt : closed NumberKind -> closed NumberKind -> closed BitKind
| Eq : closed NumberKind -> closed NumberKind -> closed BitKind.

Definition compact_type (k : kind) := match k with NumberKind => mnat | BitKind => mbool end.
Definition native_type (k : kind) := match k with NumberKind => nat | BitKind => bool end.
Definition reify (k : kind) : native_type k -> compact_type k :=
  match k with NumberKind => numeral | BitKind => bit end.

Fixpoint eval_compact {k} (e : closed k) : compact_type k :=
  match e with
  | Zero => mz
  | Next a => ms (eval_compact a)
  | Alias a => eval_compact a
  | Add a b => madd (eval_compact a) (eval_compact b)
  | Le a b => mleb (eval_compact a) (eval_compact b)
  | Lt a b => mltb (eval_compact a) (eval_compact b)
  | Eq a b => meqb (eval_compact a) (eval_compact b)
  end.

Fixpoint eval_native {k} (e : closed k) : native_type k :=
  match e with
  | Zero => 0
  | Next a => S (eval_native a)
  | Alias a => eval_native a
  | Add a b => Nat.add (eval_native a) (eval_native b)
  | Le a b => Nat.leb (eval_native a) (eval_native b)
  | Lt a b => Nat.ltb (eval_native a) (eval_native b)
  | Eq a b => Nat.eqb (eval_native a) (eval_native b)
  end.

Theorem closed_arithmetic_exact : forall k (e : closed k),
  reify k (eval_native e) = eval_compact e.
Proof.
  intros k e. induction e; cbn [reify eval_native eval_compact numeral] in *.
  - reflexivity.
  - now rewrite IHe.
  - exact IHe.
  - now rewrite reify_add, IHe1, IHe2.
  - now rewrite reify_leb, IHe1, IHe2.
  - now rewrite reify_ltb, IHe1, IHe2.
  - now rewrite reify_eqb, IHe1, IHe2.
Qed.

(* Interpret the resident syntax by the actual [map definitions](MapKernel.v),
   independently of the work list, native arithmetic and fuel checks. *)
Module Calls.
Import Fusion.Resident.
Module A := Arithmetic.

Inductive Denotes (e : A.prefix) : node -> mnat -> Prop :=
| Dzero : Denotes e A.zero mz
| Dsucc t a : Denotes e t a -> Denotes e (Apply A.succ t) (ms a)
| Dalias i t a : A.defs e i = Some (i,A.number,t,false) ->
    Denotes e t a -> Denotes e (Constant i) a
| Dplus t u a b : A.defs e 10 = Some (A.template A.Add) ->
    Denotes e t a -> Denotes e u b ->
    Denotes e (Apply (Apply (Constant 10) t) u) (madd a b).

Theorem denote e t n v c : A.Reads e t n v c -> Denotes e t (numeral n).
Proof.
  intro R. induction R; [constructor|constructor; assumption|econstructor; eassumption|].
  rewrite reify_add. econstructor; eassumption.
Qed.

Theorem derive e t a : Denotes e t a -> exists v c, A.Reads e t (code a) v c.
Proof.
  intro D. induction D; cbn [code].
  - exists 1,1. constructor.
  - destruct IHD as (v & c & R). do 2 eexists. constructor. exact R.
  - destruct IHD as (v & c & R). do 2 eexists. econstructor; eassumption.
  - destruct IHD1 as (v & c & R). destruct IHD2 as (w & d & S).
    rewrite add_exact. do 2 eexists. econstructor; eassumption.
Qed.

Definition apply_map op a b :=
  match op with
  | A.Add => A.numeral (code (madd a b))
  | A.Le => A.bit (truth (mleb a b))
  | A.Lt => A.bit (truth (mltb a b))
  | A.Eq => A.bit (truth (meqb a b))
  end.

Lemma operation_exact op x y :
  A.result op x y = apply_map op (numeral x) (numeral y).
Proof.
  destruct op; cbn [apply_map A.result];
    rewrite ?add_exact, ?leb_exact, ?ltb_exact, ?eqb_exact, !numeral_exact; reflexivity.
Qed.

Definition Interprets ev :=
  let e := A.before ev in
  A.Declared e (A.op ev) /\
  exists x y, Denotes e (A.left ev) x /\ Denotes e (A.right ev) y /\
    A.answer ev = apply_map (A.op ev) x y.

Theorem correct ev : A.Valid ev -> Interprets ev.
Proof.
  unfold A.Valid, Interprets. rewrite A.reduce_exact.
  intros (D & _ & x & y & (_ & v & c & X & _) & (_ & w & d & Y & _) & _ & R).
  split; [exact D|]. exists (numeral x),(numeral y). rewrite R, operation_exact.
  eauto using denote.
Qed.

Theorem replay rows : forallb A.agrees rows = true -> Forall Interprets rows.
Proof.
  rewrite A.transcript, !Forall_forall. intros H ev I. now apply correct, H.
Qed.

End Calls.

Theorem ne_exact : forall x y, truth (holdfast_ne_nat x y) = negb (Nat.eqb (code x) (code y)).
Proof. intros x y. unfold holdfast_ne_nat. now rewrite not_exact, eqb_exact. Qed.

Lemma reflect_same : forall x y, code x = code y -> same mnat x y.
Proof.
  intros x y H. apply same_iff. apply (f_equal numeral) in H. now rewrite !code_exact in H.
Qed.

(* Equations for the total functions in the two generated representations.
   The source contract bounds access to keys below the declared size. *)
Theorem read_repeat : forall (A : Type) n (x : A) k,
  Provider_Read A (Provider_Repeat A n x) k = x.
Proof. reflexivity. Qed.

Theorem read_fill : forall (A : Type) m s e (x : A) k,
  Provider_Read A (Provider_Fill A m s e x) k =
  if andb (Nat.leb (code s) (code k)) (Nat.ltb (code k) (code e))
  then x else Provider_Read A m k.
Proof.
  intros A m s e x k. rewrite <- leb_exact, <- ltb_exact, <- and_exact, <- choose_exact.
  reflexivity.
Qed.

Theorem read_set : forall (A : Type) m k (x : A) j,
  Provider_Read A (Provider_Set A m k x) j =
  if Nat.eqb (code j) (code k) then x else Provider_Read A m j.
Proof.
  intros A m k x j. rewrite <- eqb_exact, <- choose_exact. reflexivity.
Qed.

Theorem read_roster : forall m s a b h,
  Provider_Read mnat (Roster_AssignDay m s a b) h =
  if andb (Nat.leb (code s + 5) (code h)) (Nat.ltb (code h) (code s + 9)) then b
  else if andb (Nat.leb (code s) (code h)) (Nat.ltb (code h) (code s + 4)) then a
  else Provider_Read mnat m h.
Proof.
  intros m s a b h. unfold Roster_AssignDay. rewrite !read_fill, !add_exact. reflexivity.
Qed.

Theorem off_shift_exact : forall m s h, same mbool (off_shift m s h) yes <->
  code h < code (Provider_Map_Size mnat m) /\
  ~ (code s <= code h /\ code h < code s + 4) /\
  ~ (code s + 5 <= code h /\ code h < code s + 9).
Proof.
  intros m s h. rewrite same_iff.
  assert (Y : forall b, b = yes <-> truth b = true) by (intros []; cbn; intuition discriminate).
  rewrite Y. unfold off_shift, valid, am, pm, inside.
  rewrite !and_exact, !not_exact, !and_exact, !ltb_exact, !leb_exact, !add_exact.
  rewrite !Bool.andb_true_iff, !Bool.negb_true_iff, <- !Bool.not_true_iff_false,
    !Bool.andb_true_iff, !Nat.ltb_lt, !Nat.leb_le.
  change (code four) with 4. change (code five) with 5. change (code nine) with 9.
  tauto.
Qed.

(* The two applications of the public frame law supply different proofs.
   Their endpoints must meet at the read from the intermediate map. *)
Definition first_edge := Equal (Name 0) (Name 1).
Definition second_edge := Equal (Name 1) (Name 2).
Definition join_goal := Arrow first_edge (Arrow second_edge (Equal (Name 0) (Name 2))).

Theorem checked_join : forall x y z, same mnat x y -> same mnat y z -> same mnat x z.
Proof.
  intros x y z u v.
  assert (H : replay_bytes join_goal join_evidence = true) by reflexivity.
  pose proof (replay_bytes_valid _ _ H
    (fun n => match n with 0 => code x | 1 => code y | _ => code z end)
    (fun _ => False)) as K.
  apply reflect_same. apply K.
  - exact (u (fun w => code x = code w) eq_refl).
  - exact (v (fun w => code y = code w) eq_refl).
Qed.

Theorem frame : forall (m : Provider_Map mnat) s a b h,
  same mbool (off_shift m s h) yes ->
  same mnat (Provider_Read mnat (Roster_AssignDay m s a b) h) (Provider_Read mnat m h).
Proof.
  intros m s a b h p.
  pose proof (holdfast_and_left (holdfast_and (valid m h) (am s h)) (pm s h) p) as both.
  pose proof (holdfast_and_left (valid m h) (am s h) both) as bound.
  apply (checked_join _ (Provider_Read mnat (early m s a) h)).
  - exact (Provider_ReadOutside mnat (early m s a) (madd s five) (madd s nine) b h
      bound (holdfast_and_right (holdfast_and (valid m h) (am s h)) (pm s h) p)).
  - exact (Provider_ReadOutside mnat m s (madd s four) a h
      bound (holdfast_and_right (valid m h) (am s h) both)).
Qed.

Theorem native_frame : forall m s a b h,
  code h < code (Provider_Map_Size mnat m) ->
  ~ (code s <= code h /\ code h < code s + 4) ->
  ~ (code s + 5 <= code h /\ code h < code s + 9) ->
  Provider_Read mnat (Roster_AssignDay m s a b) h = Provider_Read mnat m h.
Proof.
  intros m s a b h H A B. apply same_iff, frame, off_shift_exact. auto.
Qed.

(* A free index names the requested hour. Discharge its premise with the
   actual read, retaining the hour in the statement even when values agree. *)
Definition observation (hour : nat) (x : nat) := Equal (Name hour) (Lit x).
Definition claim (m : Provider_Map mnat) (hour expected : mnat) :=
  Arrow (observation (code hour) (code (Provider_Read mnat m hour)))
        (observation (code hour) (code expected)).

Theorem read_correct : forall m h y w, replay_bytes (claim m h y) w = true ->
  same mnat (Provider_Read mnat m h) y.
Proof.
  intros m h y w H. apply reflect_same.
  exact (replay_bytes_valid _ _ H (fun _ => code (Provider_Read mnat m h)) (fun _ => False) eq_refl).
Qed.

Theorem at_eight : same mnat (Provider_Read mnat (Roster_Tuesday mt) eight) one.
Proof. apply (read_correct _ _ _ first_evidence). reflexivity. Qed.

Theorem at_twelve : same mnat (Provider_Read mnat (Roster_Tuesday mt) twelve) mz.
Proof. apply (read_correct _ _ _ gap_evidence). reflexivity. Qed.

Theorem at_thirteen : same mnat (Provider_Read mnat (Roster_Tuesday mt) thirteen) two.
Proof. apply (read_correct _ _ _ second_evidence). reflexivity. Qed.

Theorem at_seventeen : same mnat (Provider_Read mnat (Roster_Tuesday mt) seventeen) mz.
Proof. apply (read_correct _ _ _ end_evidence). reflexivity. Qed.

Definition other := Roster_AssignDay (Provider_Repeat mnat day five) two one four.

Theorem at_six : same mnat (Provider_Read mnat other (ms five)) five.
Proof. apply (read_correct _ _ _ before_evidence). reflexivity. Qed.

Theorem at_seven : same mnat (Provider_Read mnat other (ms (ms five))) four.
Proof. apply (read_correct _ _ _ start_evidence). reflexivity. Qed.

Theorem changed_hour_refused :
  replay_bytes (claim (Roster_Tuesday mt) seventeen mz) changed_hour = false.
Proof. reflexivity. Qed.

Theorem changed_result_refused :
  replay_bytes (claim (Roster_Tuesday mt) twelve one) changed_result = false.
Proof. reflexivity. Qed.

(* Exercise the complete batch with the independently supplied certificates.
   The last slot to finish is the first one in the published order. *)
Definition roster_jobs :=
  [Task 0 join_goal join_evidence;
   Task 1 (claim (Roster_Tuesday mt) eight one) first_evidence;
   Task 2 (claim (Roster_Tuesday mt) twelve mz) gap_evidence;
   Task 3 (claim (Roster_Tuesday mt) thirteen two) second_evidence;
   Task 4 (claim (Roster_Tuesday mt) seventeen mz) end_evidence;
   Task 5 (claim other (ms five) five) before_evidence;
   Task 6 (claim other (ms (ms five)) four) start_evidence].

Theorem roster_batch : batch roster_jobs (rev roster_jobs) = Some roster_jobs.
Proof. reflexivity. Qed.

End MapBridge.
