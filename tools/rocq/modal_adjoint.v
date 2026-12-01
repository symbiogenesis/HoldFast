(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
Import ListNotations.

(* Modal-adjoint lattice and capture reachability for [modal-staged-polymorphism](../../docs/extensions/modal-staged-polymorphism.md#modal-and-adjoint-unification). *)
Module ModalAdjoint.

(* ================================================================= *)
(* Part 1: Five Orthogonal Modal Axes                                *)
(* ================================================================= *)

Inductive Locality : Type :=
| Local
| Global.

Inductive Uniqueness : Type :=
| Unique
| Aliased.

Inductive Linearity : Type :=
| Once
| Many.

Inductive Contention : Type :=
| Uncontended
| Shared
| Contended.

Inductive Portability : Type :=
| Nonportable
| Portable.

Definition loc_le (a b : Locality) : bool :=
  match a, b with
  | Local, Global => false
  | _, _ => true
  end.

Definition loc_join (a b : Locality) : Locality :=
  match a, b with
  | Local, _ => Local
  | _, Local => Local
  | Global, Global => Global
  end.

Definition loc_meet (a b : Locality) : Locality :=
  match a, b with
  | Global, _ => Global
  | _, Global => Global
  | Local, Local => Local
  end.

Definition uniq_le (a b : Uniqueness) : bool :=
  match a, b with
  | Aliased, Unique => false
  | _, _ => true
  end.

Definition uniq_join (a b : Uniqueness) : Uniqueness :=
  match a, b with
  | Aliased, _ => Aliased
  | _, Aliased => Aliased
  | Unique, Unique => Unique
  end.

Definition uniq_meet (a b : Uniqueness) : Uniqueness :=
  match a, b with
  | Unique, _ => Unique
  | _, Unique => Unique
  | Aliased, Aliased => Aliased
  end.

Definition lin_le (a b : Linearity) : bool :=
  match a, b with
  | Once, Many => false
  | _, _ => true
  end.

Definition lin_join (a b : Linearity) : Linearity :=
  match a, b with
  | Once, _ => Once
  | _, Once => Once
  | Many, Many => Many
  end.

Definition lin_meet (a b : Linearity) : Linearity :=
  match a, b with
  | Many, _ => Many
  | _, Many => Many
  | Once, Once => Once
  end.

Definition cont_rank (c : Contention) : nat :=
  match c with
  | Contended => 0
  | Shared => 1
  | Uncontended => 2
  end.

Definition cont_le (a b : Contention) : bool :=
  Nat.leb (cont_rank a) (cont_rank b).

Definition cont_join (a b : Contention) : Contention :=
  match a, b with
  | Uncontended, _ => Uncontended
  | _, Uncontended => Uncontended
  | Shared, _ => Shared
  | _, Shared => Shared
  | Contended, Contended => Contended
  end.

Definition cont_meet (a b : Contention) : Contention :=
  match a, b with
  | Contended, _ => Contended
  | _, Contended => Contended
  | Shared, _ => Shared
  | _, Shared => Shared
  | Uncontended, Uncontended => Uncontended
  end.

Definition port_le (a b : Portability) : bool :=
  match a, b with
  | Nonportable, Portable => false
  | _, _ => true
  end.

Definition port_join (a b : Portability) : Portability :=
  match a, b with
  | Nonportable, _ => Nonportable
  | _, Nonportable => Nonportable
  | Portable, Portable => Portable
  end.

Definition port_meet (a b : Portability) : Portability :=
  match a, b with
  | Portable, _ => Portable
  | _, Portable => Portable
  | Nonportable, Nonportable => Nonportable
  end.

Record Mode : Type := mkMode {
  m_loc : Locality;
  m_uniq : Uniqueness;
  m_lin : Linearity;
  m_cont : Contention;
  m_port : Portability;
}.

Definition mode_le (a b : Mode) : bool :=
  loc_le (m_loc a) (m_loc b) &&
  uniq_le (m_uniq a) (m_uniq b) &&
  lin_le (m_lin a) (m_lin b) &&
  cont_le (m_cont a) (m_cont b) &&
  port_le (m_port a) (m_port b).

Definition mode_join (a b : Mode) : Mode :=
  mkMode
    (loc_join (m_loc a) (m_loc b))
    (uniq_join (m_uniq a) (m_uniq b))
    (lin_join (m_lin a) (m_lin b))
    (cont_join (m_cont a) (m_cont b))
    (port_join (m_port a) (m_port b)).

Definition mode_meet (a b : Mode) : Mode :=
  mkMode
    (loc_meet (m_loc a) (m_loc b))
    (uniq_meet (m_uniq a) (m_uniq b))
    (lin_meet (m_lin a) (m_lin b))
    (cont_meet (m_cont a) (m_cont b))
    (port_meet (m_port a) (m_port b)).

Lemma loc_le_refl : forall a, loc_le a a = true.
Proof. intros []; reflexivity. Qed.
Lemma loc_le_antisym : forall a b, loc_le a b = true -> loc_le b a = true -> a = b.
Proof. intros [] [] ? ?; try discriminate; reflexivity. Qed.
Lemma loc_le_trans : forall a b c, loc_le a b = true -> loc_le b c = true -> loc_le a c = true.
Proof. intros [] [] [] ? ?; try discriminate; reflexivity. Qed.
Lemma loc_join_ub_l : forall a b, loc_le a (loc_join a b) = true.
Proof. intros [] []; reflexivity. Qed.
Lemma loc_join_ub_r : forall a b, loc_le b (loc_join a b) = true.
Proof. intros [] []; reflexivity. Qed.
Lemma loc_join_lub : forall a b u, loc_le a u = true -> loc_le b u = true -> loc_le (loc_join a b) u = true.
Proof. intros [] [] [] ? ?; try discriminate; reflexivity. Qed.
Lemma loc_meet_lb_l : forall a b, loc_le (loc_meet a b) a = true.
Proof. intros [] []; reflexivity. Qed.
Lemma loc_meet_lb_r : forall a b, loc_le (loc_meet a b) b = true.
Proof. intros [] []; reflexivity. Qed.
Lemma loc_meet_glb : forall l a b, loc_le l a = true -> loc_le l b = true -> loc_le l (loc_meet a b) = true.
Proof. intros [] [] [] ? ?; try discriminate; reflexivity. Qed.

Lemma uniq_le_refl : forall a, uniq_le a a = true.
Proof. intros []; reflexivity. Qed.
Lemma uniq_le_antisym : forall a b, uniq_le a b = true -> uniq_le b a = true -> a = b.
Proof. intros [] [] ? ?; try discriminate; reflexivity. Qed.
Lemma uniq_le_trans : forall a b c, uniq_le a b = true -> uniq_le b c = true -> uniq_le a c = true.
Proof. intros [] [] [] ? ?; try discriminate; reflexivity. Qed.
Lemma uniq_join_ub_l : forall a b, uniq_le a (uniq_join a b) = true.
Proof. intros [] []; reflexivity. Qed.
Lemma uniq_join_ub_r : forall a b, uniq_le b (uniq_join a b) = true.
Proof. intros [] []; reflexivity. Qed.
Lemma uniq_join_lub : forall a b u, uniq_le a u = true -> uniq_le b u = true -> uniq_le (uniq_join a b) u = true.
Proof. intros [] [] [] ? ?; try discriminate; reflexivity. Qed.
Lemma uniq_meet_lb_l : forall a b, uniq_le (uniq_meet a b) a = true.
Proof. intros [] []; reflexivity. Qed.
Lemma uniq_meet_lb_r : forall a b, uniq_le (uniq_meet a b) b = true.
Proof. intros [] []; reflexivity. Qed.
Lemma uniq_meet_glb : forall l a b, uniq_le l a = true -> uniq_le l b = true -> uniq_le l (uniq_meet a b) = true.
Proof. intros [] [] [] ? ?; try discriminate; reflexivity. Qed.

Lemma lin_le_refl : forall a, lin_le a a = true.
Proof. intros []; reflexivity. Qed.
Lemma lin_le_antisym : forall a b, lin_le a b = true -> lin_le b a = true -> a = b.
Proof. intros [] [] ? ?; try discriminate; reflexivity. Qed.
Lemma lin_le_trans : forall a b c, lin_le a b = true -> lin_le b c = true -> lin_le a c = true.
Proof. intros [] [] [] ? ?; try discriminate; reflexivity. Qed.
Lemma lin_join_ub_l : forall a b, lin_le a (lin_join a b) = true.
Proof. intros [] []; reflexivity. Qed.
Lemma lin_join_ub_r : forall a b, lin_le b (lin_join a b) = true.
Proof. intros [] []; reflexivity. Qed.
Lemma lin_join_lub : forall a b u, lin_le a u = true -> lin_le b u = true -> lin_le (lin_join a b) u = true.
Proof. intros [] [] [] ? ?; try discriminate; reflexivity. Qed.
Lemma lin_meet_lb_l : forall a b, lin_le (lin_meet a b) a = true.
Proof. intros [] []; reflexivity. Qed.
Lemma lin_meet_lb_r : forall a b, lin_le (lin_meet a b) b = true.
Proof. intros [] []; reflexivity. Qed.
Lemma lin_meet_glb : forall l a b, lin_le l a = true -> lin_le l b = true -> lin_le l (lin_meet a b) = true.
Proof. intros [] [] [] ? ?; try discriminate; reflexivity. Qed.

Lemma cont_le_refl : forall a, cont_le a a = true.
Proof. intros []; reflexivity. Qed.
Lemma cont_le_antisym : forall a b, cont_le a b = true -> cont_le b a = true -> a = b.
Proof. intros [] [] ? ?; try discriminate; reflexivity. Qed.
Lemma cont_le_trans : forall a b c, cont_le a b = true -> cont_le b c = true -> cont_le a c = true.
Proof. intros [] [] [] ? ?; try discriminate; reflexivity. Qed.
Lemma cont_join_ub_l : forall a b, cont_le a (cont_join a b) = true.
Proof. intros [] []; reflexivity. Qed.
Lemma cont_join_ub_r : forall a b, cont_le b (cont_join a b) = true.
Proof. intros [] []; reflexivity. Qed.
Lemma cont_join_lub : forall a b u, cont_le a u = true -> cont_le b u = true -> cont_le (cont_join a b) u = true.
Proof. intros [] [] [] ? ?; try discriminate; reflexivity. Qed.
Lemma cont_meet_lb_l : forall a b, cont_le (cont_meet a b) a = true.
Proof. intros [] []; reflexivity. Qed.
Lemma cont_meet_lb_r : forall a b, cont_le (cont_meet a b) b = true.
Proof. intros [] []; reflexivity. Qed.
Lemma cont_meet_glb : forall l a b, cont_le l a = true -> cont_le l b = true -> cont_le l (cont_meet a b) = true.
Proof. intros [] [] [] ? ?; try discriminate; reflexivity. Qed.

Lemma port_le_refl : forall a, port_le a a = true.
Proof. intros []; reflexivity. Qed.
Lemma port_le_antisym : forall a b, port_le a b = true -> port_le b a = true -> a = b.
Proof. intros [] [] ? ?; try discriminate; reflexivity. Qed.
Lemma port_le_trans : forall a b c, port_le a b = true -> port_le b c = true -> port_le a c = true.
Proof. intros [] [] [] ? ?; try discriminate; reflexivity. Qed.
Lemma port_join_ub_l : forall a b, port_le a (port_join a b) = true.
Proof. intros [] []; reflexivity. Qed.
Lemma port_join_ub_r : forall a b, port_le b (port_join a b) = true.
Proof. intros [] []; reflexivity. Qed.
Lemma port_join_lub : forall a b u, port_le a u = true -> port_le b u = true -> port_le (port_join a b) u = true.
Proof. intros [] [] [] ? ?; try discriminate; reflexivity. Qed.
Lemma port_meet_lb_l : forall a b, port_le (port_meet a b) a = true.
Proof. intros [] []; reflexivity. Qed.
Lemma port_meet_lb_r : forall a b, port_le (port_meet a b) b = true.
Proof. intros [] []; reflexivity. Qed.
Lemma port_meet_glb : forall l a b, port_le l a = true -> port_le l b = true -> port_le l (port_meet a b) = true.
Proof. intros [] [] [] ? ?; try discriminate; reflexivity. Qed.

Theorem mode_le_refl : forall a, mode_le a a = true.
Proof.
  intros [la ua lna ca pa]. unfold mode_le; cbn.
  rewrite loc_le_refl, uniq_le_refl, lin_le_refl, cont_le_refl, port_le_refl.
  reflexivity.
Qed.

Theorem mode_le_antisym : forall a b,
  mode_le a b = true -> mode_le b a = true -> a = b.
Proof.
  intros [la ua lna ca pa] [lb ub lnb cb pb] Hab Hba.
  unfold mode_le in *; cbn in *.
  rewrite !Bool.andb_true_iff in Hab, Hba.
  destruct Hab as [[[[Hl1 Hu1] Hln1] Hc1] Hp1].
  destruct Hba as [[[[Hl2 Hu2] Hln2] Hc2] Hp2].
  f_equal.
  - exact (loc_le_antisym _ _ Hl1 Hl2).
  - exact (uniq_le_antisym _ _ Hu1 Hu2).
  - exact (lin_le_antisym _ _ Hln1 Hln2).
  - exact (cont_le_antisym _ _ Hc1 Hc2).
  - exact (port_le_antisym _ _ Hp1 Hp2).
Qed.

Theorem mode_le_trans : forall a b c,
  mode_le a b = true -> mode_le b c = true -> mode_le a c = true.
Proof.
  intros [la ua lna ca pa] [lb ub lnb cb pb] [lc uc lnc cc pc] Hab Hbc.
  unfold mode_le in *; cbn in *.
  rewrite !Bool.andb_true_iff in Hab, Hbc |- *.
  destruct Hab as [[[[Hl1 Hu1] Hln1] Hc1] Hp1].
  destruct Hbc as [[[[Hl2 Hu2] Hln2] Hc2] Hp2].
  repeat split.
  - exact (loc_le_trans _ _ _ Hl1 Hl2).
  - exact (uniq_le_trans _ _ _ Hu1 Hu2).
  - exact (lin_le_trans _ _ _ Hln1 Hln2).
  - exact (cont_le_trans _ _ _ Hc1 Hc2).
  - exact (port_le_trans _ _ _ Hp1 Hp2).
Qed.

Theorem mode_join_ub_l : forall a b, mode_le a (mode_join a b) = true.
Proof.
  intros [la ua lna ca pa] [lb ub lnb cb pb].
  unfold mode_le, mode_join; cbn.
  rewrite loc_join_ub_l, uniq_join_ub_l, lin_join_ub_l, cont_join_ub_l, port_join_ub_l.
  reflexivity.
Qed.

Theorem mode_join_ub_r : forall a b, mode_le b (mode_join a b) = true.
Proof.
  intros [la ua lna ca pa] [lb ub lnb cb pb].
  unfold mode_le, mode_join; cbn.
  rewrite loc_join_ub_r, uniq_join_ub_r, lin_join_ub_r, cont_join_ub_r, port_join_ub_r.
  reflexivity.
Qed.

Theorem mode_join_lub : forall a b u,
  mode_le a u = true -> mode_le b u = true -> mode_le (mode_join a b) u = true.
Proof.
  intros [la ua lna ca pa] [lb ub lnb cb pb] [lu uu lnu cu pu] Hau Hbu.
  unfold mode_le, mode_join in *; cbn in *.
  rewrite !Bool.andb_true_iff in Hau, Hbu |- *.
  destruct Hau as [[[[Hl1 Hu1] Hln1] Hc1] Hp1].
  destruct Hbu as [[[[Hl2 Hu2] Hln2] Hc2] Hp2].
  repeat split.
  - exact (loc_join_lub _ _ _ Hl1 Hl2).
  - exact (uniq_join_lub _ _ _ Hu1 Hu2).
  - exact (lin_join_lub _ _ _ Hln1 Hln2).
  - exact (cont_join_lub _ _ _ Hc1 Hc2).
  - exact (port_join_lub _ _ _ Hp1 Hp2).
Qed.

Theorem mode_meet_lb_l : forall a b, mode_le (mode_meet a b) a = true.
Proof.
  intros [la ua lna ca pa] [lb ub lnb cb pb].
  unfold mode_le, mode_meet; cbn.
  rewrite loc_meet_lb_l, uniq_meet_lb_l, lin_meet_lb_l, cont_meet_lb_l, port_meet_lb_l.
  reflexivity.
Qed.

Theorem mode_meet_lb_r : forall a b, mode_le (mode_meet a b) b = true.
Proof.
  intros [la ua lna ca pa] [lb ub lnb cb pb].
  unfold mode_le, mode_meet; cbn.
  rewrite loc_meet_lb_r, uniq_meet_lb_r, lin_meet_lb_r, cont_meet_lb_r, port_meet_lb_r.
  reflexivity.
Qed.

Theorem mode_meet_glb : forall l a b,
  mode_le l a = true -> mode_le l b = true -> mode_le l (mode_meet a b) = true.
Proof.
  intros [ll ul lnl cl pl] [la ua lna ca pa] [lb ub lnb cb pb] Hla Hlb.
  unfold mode_le, mode_meet in *; cbn in *.
  rewrite !Bool.andb_true_iff in Hla, Hlb |- *.
  destruct Hla as [[[[Hl1 Hu1] Hln1] Hc1] Hp1].
  destruct Hlb as [[[[Hl2 Hu2] Hln2] Hc2] Hp2].
  repeat split.
  - exact (loc_meet_glb _ _ _ Hl1 Hl2).
  - exact (uniq_meet_glb _ _ _ Hu1 Hu2).
  - exact (lin_meet_glb _ _ _ Hln1 Hln2).
  - exact (cont_meet_glb _ _ _ Hc1 Hc2).
  - exact (port_meet_glb _ _ _ Hp1 Hp2).
Qed.

(* ================================================================= *)
(* Part 2: Reachability Capture Sets                                 *)
(* ================================================================= *)

Definition CapId := nat.
Definition CaptureSet := list CapId.

Definition cap_mem (c : CapId) (s : CaptureSet) : bool :=
  existsb (Nat.eqb c) s.

Definition cap_sub (a b : CaptureSet) : Prop :=
  forall c, cap_mem c a = true -> cap_mem c b = true.

Definition cap_union (a b : CaptureSet) : CaptureSet := a ++ b.

Definition cap_disjoint (a b : CaptureSet) : Prop :=
  forall c, cap_mem c a = true -> cap_mem c b = false.

Theorem cap_sub_refl : forall a, cap_sub a a.
Proof.
  intros a c H. exact H.
Qed.

Theorem cap_sub_trans : forall a b c,
  cap_sub a b -> cap_sub b c -> cap_sub a c.
Proof.
  intros a b c Hab Hbc x Hx.
  apply Hbc, Hab, Hx.
Qed.

Theorem cap_disjoint_sym : forall a b,
  cap_disjoint a b -> cap_disjoint b a.
Proof.
  intros a b Hdisj c Hcb.
  destruct (cap_mem c a) eqn:Hca; [| reflexivity].
  pose proof (Hdisj c Hca) as Hfalse.
  rewrite Hcb in Hfalse. discriminate.
Qed.

(* ================================================================= *)
(* Part 3: Mode Crossing and Capture Escape Safety                   *)
(* ================================================================= *)

Inductive ShapeKind : Type :=
| ShapeScalar
| ShapeImmutableFlat
| ShapeMutableRef
| ShapeCapability.

Definition can_cross (sh : ShapeKind) (from_m to_m : Mode) : bool :=
  match sh with
  | ShapeScalar => true
  | ShapeImmutableFlat => uniq_le (m_uniq from_m) (m_uniq to_m)
  | ShapeMutableRef => mode_le from_m to_m
  | ShapeCapability => mode_le from_m to_m
  end.

Definition capture_crossing (sh : ShapeKind) (from_m to_m : Mode) (cs : CaptureSet) : bool :=
  match cs with
  | [] => can_cross sh from_m to_m
  | _ :: _ => mode_le from_m to_m
  end.

Theorem capture_crossing_requires_subtyping : forall sh from_m to_m cs,
  cs <> [] ->
  capture_crossing sh from_m to_m cs = true ->
  mode_le from_m to_m = true.
Proof.
  intros sh from_m to_m [| c cs] Hcaptures Hcross.
  - contradiction.
  - exact Hcross.
Qed.

Theorem mode_cross_scalar_global : forall m1 m2,
  can_cross ShapeScalar m1 m2 = true.
Proof.
  intros m1 m2. reflexivity.
Qed.

Theorem mode_cross_immutable_flat_local_to_global : forall u l1 l2 c1 c2 p1 p2,
  can_cross ShapeImmutableFlat
    (mkMode Local u l1 c1 p1)
    (mkMode Global u l2 c2 p2) = true.
Proof.
  intros u l1 l2 c1 c2 p1 p2. unfold can_cross; cbn. apply uniq_le_refl.
Qed.

Theorem mode_cross_immutable_flat_aliased_to_unique_refused : forall l1 l2 lc1 lc2 c1 c2 p1 p2,
  can_cross ShapeImmutableFlat
    (mkMode l1 Aliased lc1 c1 p1)
    (mkMode l2 Unique lc2 c2 p2) = false.
Proof.
  intros. reflexivity.
Qed.

Theorem mode_cross_ref_refused : forall u l c p,
  can_cross ShapeMutableRef
    (mkMode Local u l c p)
    (mkMode Global u l c p) = false.
Proof.
  intros u l c p. reflexivity.
Qed.

Theorem mode_cross_cap_refused : forall u l c p,
  can_cross ShapeCapability
    (mkMode Local u l c p)
    (mkMode Global u l c p) = false.
Proof.
  intros u l c p. reflexivity.
Qed.

Definition lock_mode (m : Mode) : Mode :=
  mkMode Local (m_uniq m) (m_lin m) (m_cont m) (m_port m).

Definition unlock_mode (m : Mode) : Mode :=
  mkMode Global (m_uniq m) (m_lin m) (m_cont m) (m_port m).

Theorem lock_unlock_galois : forall a b,
  mode_le (unlock_mode a) b = true <-> mode_le a (lock_mode b) = true.
Proof.
  intros [la ua lna ca pa] [lb ub lnb cb pb].
  unfold mode_le, unlock_mode, lock_mode; cbn.
  destruct la, lb; cbn; split; intro H; exact H.
Qed.

Theorem unlock_lock_counit : forall m,
  mode_le (unlock_mode (lock_mode m)) m = true.
Proof.
  intros [l u ln c p].
  unfold mode_le, unlock_mode, lock_mode; cbn.
  destruct l; cbn; rewrite uniq_le_refl, lin_le_refl, cont_le_refl, port_le_refl; reflexivity.
Qed.

Theorem lock_unlock_unit : forall m,
  mode_le m (lock_mode (unlock_mode m)) = true.
Proof.
  intros [l u ln c p].
  unfold mode_le, unlock_mode, lock_mode; cbn.
  destruct l; cbn; rewrite uniq_le_refl, lin_le_refl, cont_le_refl, port_le_refl; reflexivity.
Qed.

Definition cap_is_global (env_loc : CapId -> Locality) (c : CapId) : bool :=
  match env_loc c with
  | Global => true
  | Local => false
  end.

Definition all_caps_global (env_loc : CapId -> Locality) (cs : CaptureSet) : bool :=
  forallb (cap_is_global env_loc) cs.

Definition ClosureValid (env_loc : CapId -> Locality) (target : Mode) (cs : CaptureSet) : Prop :=
  match m_loc target with
  | Local => True
  | Global => all_caps_global env_loc cs = true
  end.

Lemma closure_valid_union : forall env_loc m c1 c2,
  ClosureValid env_loc m c1 ->
  ClosureValid env_loc m c2 ->
  ClosureValid env_loc m (cap_union c1 c2).
Proof.
  intros env_loc m c1 c2 H1 H2.
  unfold ClosureValid in *.
  destruct (m_loc m); [exact I |].
  unfold cap_union, all_caps_global in *.
  rewrite forallb_app, H1, H2. reflexivity.
Qed.

Theorem local_capture_cannot_escape_global : forall env_loc cs c target,
  m_loc target = Global ->
  cap_mem c cs = true ->
  env_loc c = Local ->
  ~ ClosureValid env_loc target cs.
Proof.
  intros env_loc cs c target Hloc Hmem Hc Hval.
  unfold ClosureValid in Hval. rewrite Hloc in Hval.
  unfold all_caps_global in Hval.
  rewrite forallb_forall in Hval.
  unfold cap_mem in Hmem. rewrite existsb_exists in Hmem.
  destruct Hmem as [c' [HIn Heq]].
  apply Nat.eqb_eq in Heq. subst c'.
  pose proof (Hval c HIn) as Hglob.
  unfold cap_is_global in Hglob. rewrite Hc in Hglob. discriminate.
Qed.

Inductive ModalExpr : Type :=
| MEVar (x : nat) (sh : ShapeKind) (m : Mode) (cs : CaptureSet)
| MELock (cs : CaptureSet) (inner : ModalExpr)
| MEUnlock (inner : ModalExpr)
| MEWeaken (target : Mode) (inner : ModalExpr)
| MEClosure (target : Mode) (cs : CaptureSet) (body : ModalExpr)
| MECallExcl (fn_e arg_e : ModalExpr).

Inductive ModalTyped (env_loc : CapId -> Locality) :
    ModalExpr -> Mode -> CaptureSet -> Prop :=
| MT_Var : forall x sh m cs,
    ClosureValid env_loc m cs ->
    ModalTyped env_loc (MEVar x sh m cs) m cs
| MT_Lock : forall cs inner m inner_cs,
    ModalTyped env_loc inner m inner_cs ->
    cap_sub inner_cs cs ->
    ClosureValid env_loc (lock_mode m) cs ->
    ModalTyped env_loc (MELock cs inner) (lock_mode m) cs
| MT_Unlock : forall inner m cs,
    ModalTyped env_loc inner m cs ->
    ClosureValid env_loc (unlock_mode m) cs ->
    ModalTyped env_loc (MEUnlock inner) (unlock_mode m) cs
| MT_Weaken : forall inner m1 m2 cs,
    ModalTyped env_loc inner m1 cs ->
    mode_le m1 m2 = true ->
    ClosureValid env_loc m2 cs ->
    ModalTyped env_loc (MEWeaken m2 inner) m2 cs
| MT_Closure : forall target cs body bm bcs,
    ModalTyped env_loc body bm bcs ->
    cap_sub bcs cs ->
    ClosureValid env_loc target cs ->
    ModalTyped env_loc (MEClosure target cs body) target cs
| MT_CallExcl : forall fn_e arg_e mf ma cf ca,
    ModalTyped env_loc fn_e mf cf ->
    ModalTyped env_loc arg_e ma ca ->
    cap_disjoint cf ca ->
    ClosureValid env_loc (mode_join mf ma) (cap_union cf ca) ->
    ModalTyped env_loc (MECallExcl fn_e arg_e) (mode_join mf ma) (cap_union cf ca).

Theorem modal_typed_closure_valid : forall env_loc e m cs,
  ModalTyped env_loc e m cs ->
  ClosureValid env_loc m cs.
Proof.
  intros env_loc e m cs HT.
  induction HT; assumption.
Qed.

Theorem modal_subsumption_sound : forall env_loc inner m1 m2 cs,
  ModalTyped env_loc inner m1 cs ->
  mode_le m1 m2 = true ->
  ClosureValid env_loc m2 cs ->
  ModalTyped env_loc (MEWeaken m2 inner) m2 cs.
Proof.
  intros env_loc inner m1 m2 cs HT Hle Hval.
  exact (MT_Weaken env_loc inner m1 m2 cs HT Hle Hval).
Qed.

End ModalAdjoint.
