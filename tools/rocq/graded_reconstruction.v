(* SPDX-License-Identifier: Apache-2.0 *)
(* Completeness of the [explicit natural grade checker](graded_pure.v#check_with).
   Declarations and both output rows are part of the judgment. The
   allowance predicate is a parameter, including its decision procedure. *)
From Stdlib Require Import List Arith.PeanoNat Bool.Bool.
Require Import graded_pure.
Import ListNotations GradedPure.

Module GradeReconstruction.

Lemma same left right : same_demand left right -> demand_eqb left right = true.
Proof.
  unfold same_demand, demand_eqb. intro eq. rewrite forallb_forall.
  intros [x n] _. now apply Nat.eqb_eq.
Qed.

Lemma indices env i d : IndexDemand env i d -> index_demand env i = Some d.
Proof.
  induction 1 as [x [y t u] found ok|n|a b p q _ IHa _ IHb]; cbn [index_demand].
  - cbn in ok. now subst; rewrite found.
  - reflexivity.
  - now rewrite IHa, IHb.
Qed.

Lemma types env t d : TypeDemand env t d -> type_demand env t = Some d.
Proof.
  induction 1 as [env|env i d H|env x q dom cod a b ok _ IHa _ IHb|env i|env x [y t u] i found ok]; cbn [type_demand].
  - reflexivity.
  - now apply indices.
  - now rewrite ok,IHa,IHb.
  - reflexivity.
  - cbn in ok. now subst; rewrite found.
Qed.

Lemma levels env t n : UniverseLevel env t n -> universe_level env t = Some n.
Proof.
  induction 1 as [env|env i|env x q a b i j _ IHa _ IHb|env i|env x [y t u] i found ok]; cbn [universe_level].
  - reflexivity.
  - reflexivity.
  - now rewrite IHa,IHb.
  - reflexivity.
  - cbn in ok. now subst; rewrite found.
Qed.

Theorem telescope env entries out : check_telescope env entries = Some out <-> Extends env entries out.
Proof.
  split; [apply check_telescope_sound|].
  induction 1 as [env|env e rest result row new type_ok agree _ IH]; [reflexivity|].
  cbn [check_telescope]. now rewrite new,(types _ _ _ type_ok),(same _ _ agree).
Qed.

Section Allowance.
Context (allows : nat -> nat -> Prop) (test : nat -> nat -> bool)
  (rule : forall used bound, test used bound = true <-> allows used bound).

Theorem inference env subject result :
  infer_with test env subject = Some result <-> DerivesWith allows env subject result.
Proof.
  split; [apply infer_with_sound; intros; now apply rule|].
  induction 1 as [
    env x entry row found type_ok agree
  | env i d used
  | env x q dom body cod a u v new type_ok _ IH admitted
  | env callee arg x q cod w v z b out _ IH new used cod_ok out_ok agree
  | env callee arg x q dom cod t w v z a b _ IHc _ IHa eq new type_ok
  | env x q init body t z u v out new used _ IH admitted out_ok agree
  | env callee arg x q level cod w v z b out _ IH new used level_ok cod_ok out_ok agree
  ]; cbn [infer_with].
  - now rewrite found,(types _ _ _ type_ok),(same _ _ agree).
  - now rewrite (indices _ _ _ used).
  - rewrite new,(types _ _ _ type_ok),IH. cbn [computation_demand result_type type_demand_row].
    now rewrite (proj2 (rule _ _) admitted).
  - now rewrite IH,new,(indices _ _ _ used),(types _ _ _ cod_ok),(types _ _ _ out_ok),(same _ _ agree).
  - rewrite IHc,IHa,new,(types _ _ _ type_ok).
    destruct (ty_eq_dec (canonical_type [] t) (canonical_type [] dom)); [reflexivity|contradiction].
  - now rewrite new,(indices _ _ _ used),IH,(types _ _ _ out_ok),
      (proj2 (rule _ _) admitted),(same _ _ agree).
  - now rewrite IH,new,(types _ _ _ used),(levels _ _ _ level_ok),(types _ _ _ cod_ok),
      (types _ _ _ out_ok),Nat.eqb_refl,(same _ _ agree).
Qed.

Theorem reconstruction entries subject result :
  check_with test entries subject = Some result <->
  exists env, Extends [] entries env /\ DerivesWith allows env subject result.
Proof.
  unfold check_with. split.
  - destruct (check_telescope [] entries) as [env|] eqn:E; [|discriminate].
    intro H. exists env. split; [now apply telescope|now apply inference].
  - intros [env [context derived]]. apply telescope in context. rewrite context.
    now apply inference.
Qed.

Theorem rejection entries subject : check_with test entries subject = None <->
  ~ exists env result, Extends [] entries env /\ DerivesWith allows env subject result.
Proof.
  split.
  - intros no [env [result [valid yes]]].
    assert (ok : check_with test entries subject = Some result).
    { apply reconstruction. now exists env. }
    congruence.
  - intro no. destruct (check_with test entries subject) as [result|] eqn:E; [|reflexivity].
    apply reconstruction in E as [env [valid proof]]. exfalso. apply no. now exists env,result.
Qed.

Theorem unique entries subject env env' j k :
  Extends [] entries env -> Extends [] entries env' ->
  DerivesWith allows env subject j -> DerivesWith allows env' subject k -> env = env' /\ j = k.
Proof.
  intros left right H K. apply telescope in left,right. apply inference in H,K.
  split; congruence.
Qed.
End Allowance.

Theorem exact entries subject result :
  check entries subject = Some result <->
  exists env, Extends [] entries env /\ Derives env subject result.
Proof. exact (reconstruction _ Nat.eqb Nat.eqb_eq _ _ _). Qed.

Theorem bounded entries subject result :
  check_with Nat.leb entries subject = Some result <->
  exists env, Extends [] entries env /\ DerivesWith le env subject result.
Proof. exact (reconstruction _ Nat.leb Nat.leb_le _ _ _). Qed.
End GradeReconstruction.

Module GradeAudit.
Definition telescope : forall env entries out, check_telescope env entries = Some out <->
  Extends env entries out := GradeReconstruction.telescope.
Definition reconstruction : forall (allows : nat -> nat -> Prop) test,
  (forall u q, test u q = true <-> allows u q) ->
  forall entries subject result, check_with test entries subject = Some result <->
  exists env, Extends [] entries env /\ DerivesWith allows env subject result :=
  GradeReconstruction.reconstruction.
Definition exact : forall entries subject result, check_with Nat.eqb entries subject = Some result <->
  exists env, Extends [] entries env /\ DerivesWith (@eq nat) env subject result :=
  GradeReconstruction.exact.
Definition bounded : forall entries subject result, check_with Nat.leb entries subject = Some result <->
  exists env, Extends [] entries env /\ DerivesWith le env subject result := GradeReconstruction.bounded.
Definition rejection : forall (allows : nat -> nat -> Prop) test,
  (forall u q, test u q = true <-> allows u q) ->
  forall entries subject, check_with test entries subject = None <->
  ~ exists env result, Extends [] entries env /\ DerivesWith allows env subject result :=
  GradeReconstruction.rejection.

Example later_type_only :
  let entries := [natural_binding 0; dependent_entry 1 (twice 0) [(0,2)]] in
  let output := {| result_type := Vector (twice 0);
                   computation_demand := [(1,1)]; type_demand_row := [(0,1);(0,1)] |} in
  check entries (Var 1) = Some output /\
  check_with Nat.leb entries (Var 1) = Some output /\
  uses (computation_demand output) 0 = 0 /\ uses (type_demand_row output) 0 = 2 /\
  check [natural_binding 0; dependent_entry 1 (twice 0) []] (Var 1) = None /\
  check [] (Lambda 0 2 Natural (Var 0)) = None /\
  check_with Nat.leb [] (Lambda 0 2 Natural (Var 0)) <> None /\
  check_with Nat.leb [] (Lambda 0 0 Natural (Var 0)) = None.
Proof. vm_compute. repeat split; discriminate. Qed.
End GradeAudit.
