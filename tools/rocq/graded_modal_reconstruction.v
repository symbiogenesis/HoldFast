(* SPDX-License-Identifier: Apache-2.0 *)
(* The [modal derivation](graded_modal.v#DerivesModal) permits equivalent
   row presentations at joins and extra bounded tensor slack. Reconstruct
   equal type uses and the least computation demand in the selected order. *)
From Stdlib Require Import List Arith.PeanoNat Bool.Bool Lia.
Require Import graded_pure graded_domains graded_modal graded_reconstruction.
Import ListNotations GradedPure GradedModal.

Module ModalReconstruction.
Import GradeReconstruction.

Lemma indexed s t p u : IndexedUses s t p u -> indexed_uses s t p = Some u.
Proof.
  intros H. destruct H as [n hit|i n d used hit]; cbn [indexed_uses]; rewrite hit;
    destruct (indexed_shape_eq_dec t t); try contradiction; [reflexivity|].
  rewrite (indices _ _ _ used). unfold payload_kind.
  destruct (index_eq_dec _ _); [reflexivity|contradiction].
Qed.
Lemma index_row s t u : IndexUses s t u -> index_uses s t = Some u.
Proof.
  destruct 1 as [i d H|n q hit|q i d H|t p d H]; cbn [index_uses].
  - now apply indices.
  - now rewrite hit.
  - now rewrite (indices _ _ _ H).
  - now apply indexed.
Qed.
Lemma type_row s t u : TypeUses s t u -> type_uses s t = Some u.
Proof.
  induction 1; cbn [type_uses]; try reflexivity; try assumption; try now apply index_row.
  all: try rewrite H; now rewrite IHTypeUses1,IHTypeUses2.
Qed.
Lemma boxes s p q u t : BoxDerives s p q u t -> infer_box s p = Some (q,u,t).
Proof.
  destruct 1 as [n q hit|q i d H]; cbn [infer_box]; [now rewrite hit|now rewrite (indices _ _ _ H)].
Qed.
Lemma scopes s : WellFormed s -> well_formed s = true.
Proof.
  induction 1 as [|s n k d _ IH fresh valid]; [reflexivity|].
  cbn [well_formed]. now rewrite (type_row _ _ _ valid),fresh,IH.
Qed.

Definition ord (e : bool) (x y : nat) := if e then x = y else x <= y.
Definition test (e : bool) := if e then Nat.eqb else Nat.leb.
Definition rows e a b := forall x, ord e (uses a x) (uses b x).

Lemma accepts e x y : test e x y = true <-> ord e x y.
Proof. destruct e; [apply Nat.eqb_eq|apply Nat.leb_le]. Qed.
Lemma fits e a b n q : rows e a b -> ord e (uses b n) q -> test e (uses a n) q = true.
Proof.
  intros H K. apply accepts. specialize (H n). destruct e; cbn [ord] in *; lia.
Qed.
Lemma refl e a : rows e a a.
Proof. intro x. destruct e; cbn [ord]; lia. Qed.
Lemma ident a : same_demand a a.
Proof. now intro x. Qed.
Lemma append e a b c d : rows e a b -> rows e c d -> rows e (a++c) (b++d).
Proof.
  intros H K x. rewrite !uses_append. specialize (H x). specialize (K x).
  destruct e; cbn [ord] in *; lia.
Qed.
Lemma combine a b c d : same_demand a b -> same_demand c d -> same_demand (a++c) (b++d).
Proof. intros H K x. now rewrite !uses_append,H,K. Qed.
Lemma bind e n a b : rows e a b -> rows e (without n a) (without n b).
Proof.
  intros H x. rewrite !uses_without. specialize (H x).
  destruct (Nat.eqb n x), (Nat.eqb x n), e; cbn [ord] in *; lia.
Qed.
Lemma scaled e n m a b : ord e n m -> rows e a b -> rows e (scale n a) (scale m b).
Proof.
  intros H K x. rewrite !GradedPure.uses_scale. specialize (K x). destruct e; cbn [ord] in *; nia.
Qed.
Lemma scales e n a b : rows e a b -> rows e (scale n a) (scale n b).
Proof. apply scaled. destruct e; cbn [ord]; lia. Qed.
Lemma agree a b c : same_demand a b -> same_demand b c -> demand_eqb a c = true.
Proof. intros H K. apply same. intro x. now rewrite H. Qed.
Lemma substitute x z a b c : same_demand a b -> same_demand (substitute_demand x z b) c ->
  demand_eqb (substitute_demand x z a) c = true.
Proof.
  intros H K. apply same. intro n. unfold substitute_demand in *.
  rewrite !uses_append, !uses_without, !H. specialize (K n).
  now rewrite uses_append,uses_without in K.
Qed.

Lemma branch e a b u v d : BranchDemand e u v d -> rows e a u -> rows e b v ->
  exists r, branch_demand e a b = Some r /\ rows e r d.
Proof.
  destruct e; cbn [BranchDemand branch_demand].
  - intros [uv du] H K. assert (eq : same_demand a b).
    { intro n. rewrite (H n),(K n). now apply uv. }
    rewrite (same _ _ eq). exists a. split; [reflexivity|].
    intro n. rewrite du. apply H.
  - intros D H K. exists (join_demand a b). split; [reflexivity|]. intro n.
    rewrite D,!uses_join_demand. exact (Nat.max_le_compat _ _ _ _ (H n) (K n)).
Qed.
Lemma branch_type e a b u v d : BranchDemand e u v d -> same_demand a u -> same_demand b v ->
  exists r, branch_demand e a b = Some r /\ same_demand r d.
Proof.
  destruct e; cbn [BranchDemand branch_demand].
  - intros [uv du] H K. assert (eq : same_demand a b).
    { intro n. now rewrite H,K,uv. }
    rewrite (same _ _ eq). exists a. split; [reflexivity|]. intro n. now rewrite H,du.
  - intros D H K. exists (join_demand a b). split; [reflexivity|].
    intro n. now rewrite D,!uses_join_demand,H,K.
Qed.


Lemma tensor e x y w v s :
  rows e w v -> ord e (uses v x) s -> ord e (uses v y) s ->
  test e (uses w x) (tensor_grade w x y) = true /\
  test e (uses w y) (tensor_grade w x y) = true /\ ord e (tensor_grade w x y) s.
Proof.
  intros H A B. pose proof (H x) as X. specialize (H y).
  unfold tensor_grade. rewrite !accepts. destruct e; cbn [ord] in *; lia.
Qed.
Definition sum_grade u v x y := Nat.max 1 (Nat.max (uses u x) (uses v y)).
Lemma sum e x y u v a b s : rows e u a -> rows e v b -> s = sum_grade a b x y ->
  ord e (uses a x) s -> ord e (uses b y) s ->
  test e (uses u x) (sum_grade u v x y) = true /\
  test e (uses v y) (sum_grade u v x y) = true /\ ord e (sum_grade u v x y) s.
Proof.
  intros H K -> A B. specialize (H x). specialize (K y).
  unfold sum_grade in *. rewrite !accepts. destruct e; cbn [ord] in *; lia.
Qed.

Ltac reduce_rows := cbn [bind_option used value_kind subject_uses result_type_uses andb].
Ltac same_kind := match goal with
  | |- context[kind_eq_dec ?a ?a] => destruct (kind_eq_dec a a); [|contradiction]
end.
Ltac finish := reduce_rows; eexists; eexists; split; [reflexivity|split; eauto 6 using refl, ident,
  append, combine, bind, scales, scaled].

Theorem principal e s t j :
  DerivesModal (ord e) e s t j ->
  exists u v, infer_modal (test e) e s t = Some (used (value_kind j) u v) /\
    rows e u (subject_uses j) /\ same_demand v (result_type_uses j).
Proof.
  intro H. induction H as [
    s n k r found valid
  | s i d demand
  | s p q d t boxed
  | s t p d actual
  | s n q dom body cod a u v r fresh valid _ IH ok out
  | s l r a b u v w z _ IHl _ IHr
  | s n m subject motive body q z c w v r o fn fm neq box ty _ IH ok body_ok out result
  | s t x y m subject motive body z w v r o grade fresh actual ty _ IH l r_ok body_ok out result
  | s f a q dom cod w v z u b _ IHf _ IHa valid
  | s n m subject motive body q k z a w v r o fn fm neq _ IHs ty zero _ IH ok body_ok out result
  | s q inner k u v _ IH
  | s b
  | s cond t f k u v a b c d w z _ IHc _ IHt _ IHf br type_br
  | s k inner h u v r _ IH valid
  | s k inner h r u v valid _ IH
  | s x y subj left right l r k u v a b c d w out grade fx fy _ IHs _ IHl _ IHr eq ok1 ok2 br valid ty1 ty2
  | s n q init body k z w v o fresh actual _ IH ok valid agree_out
  | s n q dom body cod a u v r fresh valid _ IH ok out
  | s f arg x q cod w v z b out _ IH actual ty valid agree_out
  ]; cbn [infer_modal used value_kind subject_uses result_type_uses] in *.
  - rewrite found. reduce_rows. rewrite (type_row _ _ _ valid). finish.
  - rewrite (indices _ _ _ demand). finish.
  - rewrite (boxes _ _ _ _ _ boxed). finish.
  - rewrite (indexed _ _ _ _ actual). finish.
  - destruct IH as [u' [v' [run [A B]]]]. rewrite fresh,(type_row _ _ _ valid),run. reduce_rows.
    rewrite (fits _ _ _ _ _ A ok),(type_row _ _ _ out). finish.
  - destruct IHl as [a' [b' [left [A B]]]], IHr as [c' [d' [right [C D]]]].
    rewrite left,right. finish.
  - destruct IH as [u' [v' [run [A B]]]].
    unfold binder_checks. rewrite fn,fm,(proj2 (Nat.eqb_neq _ _) neq),(boxes _ _ _ _ _ box).
    reduce_rows. rewrite (type_row _ _ _ ty),run. reduce_rows. same_kind.
    rewrite (type_row _ _ _ out). reduce_rows.
    rewrite (fits _ _ _ _ _ A ok),(agree _ _ _ B body_ok),(same _ _ result). finish.
  - destruct IH as [u' [v' [run [A B]]]].
    destruct (tensor _ _ _ _ _ _ A l r_ok) as [test1 [test2 smaller]].
    rewrite fresh,(indexed _ _ _ _ actual),(type_row _ _ _ ty),run. reduce_rows. same_kind.
    rewrite (type_row _ _ _ out). reduce_rows.
    rewrite test1,test2,(agree _ _ _ B body_ok),(same _ _ result). finish.
  - destruct IHf as [a' [b' [fn [A B]]]], IHa as [c' [d' [arg [C D]]]].
    rewrite fn,arg. reduce_rows. same_kind. rewrite (type_row _ _ _ valid). finish.
  - destruct IHs as [a' [b' [src [C D]]]], IH as [u' [v' [run [A B]]]].
    unfold binder_checks. rewrite fn,fm,(proj2 (Nat.eqb_neq _ _) neq),src. reduce_rows.
    rewrite (type_row _ _ _ ty). reduce_rows. rewrite zero,run. reduce_rows. same_kind.
    rewrite (type_row _ _ _ out). reduce_rows.
    rewrite (fits _ _ _ _ _ A ok),(agree _ _ _ B body_ok),(same _ _ result). finish.
  - destruct IH as [u' [v' [run [A B]]]]. rewrite run. finish.
  - finish.
  - destruct IHc as [u' [v' [src [U V]]]], IHt as [a' [b' [yes [A B]]]], IHf as [c' [d' [no [C D]]]].
    destruct (branch _ _ _ _ _ _ br A C) as [w' [branch_ok W]].
    destruct (branch_type _ _ _ _ _ _ type_br B D) as [z' [type_ok Z]].
    rewrite src. reduce_rows. rewrite yes,no. reduce_rows. same_kind.
    rewrite branch_ok,type_ok. finish.
  - destruct IH as [u' [v' [run [A B]]]]. rewrite run,(type_row _ _ _ valid). finish.
  - destruct IH as [u' [v' [run [A B]]]]. rewrite run,(type_row _ _ _ valid). finish.
  - destruct IHs as [u' [v' [src [U V]]]], IHl as [a' [b' [yes [A B]]]], IHr as [c' [d' [no [C D]]]].
    destruct (sum _ _ _ _ _ _ _ _ A C eq ok1 ok2) as [test1 [test2 smaller]].
    destruct (branch _ _ _ _ _ _ br (bind _ _ _ _ A) (bind _ _ _ _ C)) as [w' [branch_ok W]].
    rewrite fx,fy,src. reduce_rows. rewrite yes,no. reduce_rows. same_kind.
    rewrite (type_row _ _ _ valid). reduce_rows. unfold sum_grade in *.
    rewrite test1,test2,(agree _ _ _ B ty1),(agree _ _ _ D ty2),branch_ok. finish.
  - destruct IH as [u' [v' [run [A B]]]]. rewrite fresh,(indices _ _ _ actual),run. reduce_rows.
    rewrite (type_row _ _ _ valid). reduce_rows.
    rewrite (fits _ _ _ _ _ A ok),(substitute _ _ _ _ _ B agree_out). finish.
  - destruct IH as [u' [v' [run [A B]]]]. rewrite fresh,(type_row _ _ _ valid),run. reduce_rows.
    rewrite (fits _ _ _ _ _ A ok),(type_row _ _ _ out). finish.
  - destruct IH as [u' [v' [run [A B]]]]. rewrite run. reduce_rows.
    rewrite (indices _ _ _ actual),(type_row _ _ _ ty),(type_row _ _ _ valid). reduce_rows.
    rewrite (same _ _ agree_out). finish.
Qed.


Definition legal e s t k u v :=
  WellFormed s /\ exists a b, DerivesModal (ord e) e s t (used k a b) /\
    rows e a u /\ same_demand b v.

Definition compare_rows e a b :=
  forallb (fun x => test e (uses a x) (uses b x)) (map fst (a++b)).

Lemma compare_complete e a b : compare_rows e a b = true <-> rows e a b.
Proof.
  unfold compare_rows. rewrite forallb_forall. split.
  - intros H x. destruct (in_dec Nat.eq_dec x (map fst (a++b))) as [inside|outside].
    + now apply accepts,H.
    + rewrite map_app in outside. rewrite !absent_use; [destruct e; cbn [ord]; lia| |];
        intro hit; apply outside; apply in_or_app; auto.
  - intros H x _. apply accepts,H.
Qed.

Definition validate e s t k u v :=
  match check_modal (test e) e s t with
  | None => false
  | Some j => if kind_eq_dec (value_kind j) k then
      compare_rows e (subject_uses j) u && demand_eqb (result_type_uses j) v
    else false
  end.

Theorem least e s t j :
  check_modal (test e) e s t = Some j ->
  WellFormed s /\ DerivesModal (ord e) e s t j /\
  forall other, DerivesModal (ord e) e s t other ->
    value_kind j = value_kind other /\ rows e (subject_uses j) (subject_uses other) /\
    same_demand (result_type_uses j) (result_type_uses other).
Proof.
  intro H. destruct (check_modal_sound _ _ _ (fun a b => proj1 (accepts e a b)) _ _ _ H)
    as [wf derivation]. split; [exact wf|]. split; [exact derivation|].
  intros other proof. destruct (principal _ _ _ _ proof) as [u [v [run [U V]]]].
  unfold check_modal in H. rewrite (scopes _ wf),run in H. injection H as <-.
  split; [reflexivity|now split].
Qed.

Theorem decision e s t k u v : validate e s t k u v = true <-> legal e s t k u v.
Proof.
  unfold validate,legal. split.
  - destruct (check_modal _ _ _ _) as [[h a b]|] eqn:E; [|discriminate].
    destruct (least _ _ _ _ E) as [wf [valid _]]. reduce_rows.
    destruct (kind_eq_dec h k) as [->|]; [|discriminate].
    rewrite andb_true_iff,compare_complete. intros [A B]. split; [assumption|].
    exists a,b. split; [assumption|]. split; [assumption|now apply demand_eqb_sound].
  - intros [wf [a [b [derivation [A B]]]]].
    destruct (principal _ _ _ _ derivation) as [c [d [run [C D]]]].
    unfold check_modal. rewrite (scopes _ wf),run. reduce_rows. same_kind.
    rewrite andb_true_iff,compare_complete. split; [|now apply agree with b].
    intro n. specialize (C n). specialize (A n). cbn [subject_uses used] in C.
    destruct e; cbn [ord] in *; lia.
Qed.

Theorem rejection e s t : check_modal (test e) e s t = None <->
  ~ (WellFormed s /\ exists j, DerivesModal (ord e) e s t j).
Proof.
  split.
  - intros H [wf [j derivation]]. destruct (principal _ _ _ _ derivation) as [u [v [ok _]]].
    unfold check_modal in H. rewrite (scopes _ wf),ok in H. discriminate.
  - intro no. destruct (check_modal _ _ _ _) as [j|] eqn:E; [|reflexivity].
    destruct (least _ _ _ _ E) as [wf [valid _]]. exfalso. apply no. split; [assumption|now exists j].
Qed.
End ModalReconstruction.

Module ModalAudit.
Import ModalReconstruction.
Definition exact : forall s t k u v, validate true s t k u v = true <->
  WellFormed s /\ exists a b, DerivesModal (@eq nat) true s t (used k a b) /\
    same_demand a u /\ same_demand b v := decision true.
Definition bounded : forall s t k u v, validate false s t k u v = true <->
  WellFormed s /\ exists a b, DerivesModal le false s t (used k a b) /\
    (forall n, uses a n <= uses u n) /\ same_demand b v := decision false.
Definition rejection : forall e s t, check_modal (test e) e s t = None <->
  ~ (WellFormed s /\ exists j, DerivesModal (ord e) e s t j) := ModalReconstruction.rejection.
Definition least : forall s t j, bounded_check s t = Some j ->
  WellFormed s /\ DerivesModal le false s t j /\
  forall other, DerivesModal le false s t other ->
    value_kind j = value_kind other /\
    (forall n, uses (subject_uses j) n <= uses (subject_uses other) n) /\
    same_demand (result_type_uses j) (result_type_uses other) := ModalReconstruction.least false.

Definition unique_rows : forall s t j, GradedModal.check s t = Some j ->
  WellFormed s /\ DerivesModal (@eq nat) true s t j /\
  forall other, DerivesModal (@eq nat) true s t other ->
    value_kind j = value_kind other /\
    same_demand (subject_uses j) (subject_uses other) /\
    same_demand (result_type_uses j) (result_type_uses other) := ModalReconstruction.least true.

Example controls :
  let k := ProductKind NatKind (type_identity (BoxContents 0)) in
  validate true [(0,BoxNat 2)] (dependent_use 2) k [(0,1)] [(0,2)] = true /\
  validate true [(0,BoxNat 2)] (dependent_use 2) k [(0,2)] [(0,2)] = false /\
  validate false [(0,BoxNat 3)] (dependent_use 3) k [(0,2)] [(0,2)] = true /\
  validate false [(0,BoxNat 3)] (dependent_use 3) k [(0,2)] [(0,3)] = false /\
  validate false [(0,BoxNat 3)] (dependent_use 3) k [] [(0,2)] = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example indexed_slack :
  let shape := Build_indexed_shape 4 ExtentField in
  let scope := [(0,IndexedKind shape)] in
  let term := LetIndexed shape 1 2 3 (IndexedName 0) NatKind (NaturalValue (IndexVar 1)) in
  GradedModal.check scope term = None /\
  bounded_check scope term = Some (used NatKind [(0,1)] []) /\
  validate false scope term NatKind [(0,3)] [] = true /\
  validate false scope term NatKind [] [] = false /\
  validate false scope term NatKind [(0,1)] [(0,1)] = false.
Proof. vm_compute. repeat split; reflexivity. Qed.
End ModalAudit.
