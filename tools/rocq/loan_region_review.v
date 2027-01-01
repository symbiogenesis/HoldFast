(* SPDX-License-Identifier: Apache-2.0 *)
(* Validate the answers of [the region solver](../toolchain/regions.py#RegionSolver)
   against its CFG, uses, raw subset constraints, issues and invalidations. *)
From Stdlib Require Import List Arith.PeanoNat Bool.Bool Lia.
Require Import loan_semantics loan_saturation loan_saturation_exit.
Import ListNotations LoanSemantics.

Module RegionClosure.
Section Replay.
Context {X : Type} (mem : X -> list X -> bool)
  (member : forall x xs, mem x xs = true <-> In x xs)
  (generate : list X -> list X)
  (D : X -> Prop)
  (sound : forall xs, (forall x, In x xs -> D x) -> forall x, In x (generate xs) -> D x)
  (least : forall xs, incl (generate xs) xs -> forall x, D x -> In x xs).

(* Search from the empty set. Even a cyclic claim supplies only a size
   bound. Each successful iteration adds a previously absent fact. *)
Definition missing xs := find (fun x => negb (mem x xs)) (generate xs).
Fixpoint run fuel xs :=
  match fuel with
  | 0 => None
  | S k => match missing xs with
           | None => Some xs
           | Some x => run k (x :: xs)
           end
  end.
Lemma fresh xs x : (forall y, In y xs -> D y) -> missing xs = Some x -> D x /\ ~ In x xs.
Proof.
  intros valid hit. apply find_some in hit as [row absent].
  split; [now apply (sound _ valid)|]. rewrite <- member.
  now apply negb_true_iff in absent; rewrite absent.
Qed.
Lemma done fuel xs ys : (forall x, In x xs -> D x) -> run fuel xs = Some ys ->
  forall x, In x ys <-> D x.
Proof.
  revert xs. induction fuel as [|k IH]; intros xs valid hit; [discriminate|].
  cbn [run] in hit. destruct (missing xs) as [x|] eqn:E.
  - eapply IH; [|exact hit]. intros y [<-|row]; [exact (proj1 (fresh _ _ valid E))|now apply valid].
  - injection hit as <-. intro x. split; [apply valid|apply least].
    intros y row. apply member. apply find_none with (x := y) in E; [|exact row].
    now apply negb_false_iff in E.
Qed.
Lemma enough universe fuel xs : (forall x, D x -> In x universe) ->
  (forall x, In x xs -> D x) -> NoDup xs -> length universe < length xs + fuel ->
  exists ys, run fuel xs = Some ys.
Proof.
  intro cover. revert xs. induction fuel as [|k IH]; intros xs valid unique bound.
  - assert (le : length xs <= length universe).
    { apply NoDup_incl_length; [exact unique|intros x hit; now apply cover,valid]. } lia.
  - cbn [run]. destruct (missing xs) as [x|] eqn:E; [|eauto].
    destruct (fresh _ _ valid E) as [row absent].
    apply IH; [intros y [<-|hit]; auto|now constructor|cbn; lia].
Qed.

Definition equal xs ys :=
  forallb (fun x => mem x ys) xs && forallb (fun y => mem y xs) ys.
Lemma equal_iff xs ys : equal xs ys = true <-> forall x, In x xs <-> In x ys.
Proof.
  unfold equal. rewrite andb_true_iff,!forallb_forall.
  split.
  - intros [H K] x. split; intro hit; apply member; auto.
  - intros H. split; intros x hit; apply member; now apply H.
Qed.

(* Backwards liveness needs some facts that are private to a defining
   point. Include them in the bound and filter them at the public entry. *)
Definition verify keep hidden claim :=
  match run (S (length (claim ++ hidden))) [] with
  | None => false
  | Some xs => equal claim (filter keep xs)
  end.
Theorem check keep hidden claim :
  (forall x, keep x = false -> In x hidden) ->
  (verify keep hidden claim = true <-> forall x, In x claim <-> D x /\ keep x = true).
Proof.
  intro cover. unfold verify. split.
  - destruct (run _ []) as [xs|] eqn:E; [|discriminate].
    rewrite equal_iff. intros H x. rewrite H,filter_In,(done _ [] _ (fun _ h => False_ind _ h) E).
    reflexivity.
  - intro H. assert (all : forall x, D x -> In x (claim ++ hidden)).
    { intros x hit. apply in_or_app. destruct (keep x) eqn:K; [left; apply H; auto|right; auto]. }
    destruct (enough _ (S (length (claim ++ hidden))) [] all) as [ys E];
      [intros x []|apply NoDup_nil|cbn; lia|].
    rewrite E,equal_iff. intro x. rewrite H,filter_In,(done _ [] _ (fun _ h => False_ind _ h) E).
    reflexivity.
Qed.
End Replay.
End RegionClosure.

Module Region.
Record inputs := Inputs {
  edges : list (nat * nat * nat);
  declared : list (nat * nat);
  uses : list (nat * nat);
  params : list nat;
  locals : list nat;
  invalidations : list (nat * nat);
  fresh : list nat;
  outside : list (nat * nat)
}.
Definition base g i := edges i ++ flat_map
  (fun n => map (fun ab => (cn_point n,fst ab,snd ab)) (declared i)) (cfg_nodes g).

Definition successors g p :=
  match find_cfg_node g p with Some n => cn_succs n | None => [] end.
Lemma successor g p q : In q (successors g p) <-> cfg_edge g p q.
Proof.
  unfold successors,cfg_edge. destruct (find_cfg_node g p) as [n|] eqn:E.
  - split; [intro H; now exists n|intros [m [eq hit]]; now injection eq as <-].
  - split; [contradiction|intros [m [eq _]]; discriminate].
Qed.
Definition predecessors g q :=
  filter (fun p => existsb (Nat.eqb q) (successors g p)) (map cn_point (cfg_nodes g)).
Lemma predecessor g p q : In p (predecessors g q) <-> cfg_edge g p q.
Proof.
  unfold predecessors. rewrite filter_In,existsb_exists. split.
  - intros [_ [r [hit eq]]]. apply Nat.eqb_eq in eq. subst. now apply successor.
  - intro edge. split.
    + destruct edge as [n [row _]]. apply find_some in row as [inside H].
      apply Nat.eqb_eq in H. apply in_map_iff. now exists n.
    + exists q. split; [now apply successor|apply Nat.eqb_refl].
Qed.

Definition definitions g := map (@fst (nat * nat) nat) (cfg_issues g).
Definition incoming g i (x : nat * nat) :=
  mem_pair x (uses i) || negb (existsb (Nat.eqb (snd x)) (locals i) && mem_pair x (definitions g)).
Lemma hidden g i x : incoming g i x = false -> In x (definitions g).
Proof.
  unfold incoming. rewrite orb_false_iff,negb_false_iff,andb_true_iff.
  intros [_ [_ H]]. now apply mem_pair_In.
Qed.

Inductive need (g : polonius_cfg) (i : inputs) : nat * nat -> Prop :=
| use p o : In (p,o) (uses i) -> need g i (p,o)
| parameter p o : In p (cfg_exits g) -> In o (params i) -> need g i (p,o)
| require p a b : In (p,a,b) (base g i) -> need g i (p,b) -> need g i (p,a)
| back p q a : cfg_edge g p q -> need g i (q,a) -> incoming g i (q,a) = true -> need g i (p,a).

Definition live g i p a := need g i (p,a) /\ incoming g i (p,a) = true.
Definition needs g i xs :=
  uses i ++ list_prod (cfg_exits g) (params i) ++
  map (@fst (nat * nat) nat)
    (filter (fun r => mem_pair (fst (fst r),snd r) xs) (base g i)) ++
  flat_map (fun x => map (fun p => (p,snd x)) (predecessors g (fst x))) (filter (incoming g i) xs).

Lemma needs_sound g i xs : (forall x, In x xs -> need g i x) ->
  forall x, In x (needs g i xs) -> need g i x.
Proof.
  intros H [p a] hit. unfold needs in hit. rewrite !in_app_iff in hit.
  destruct hit as [row|[row|[row|row]]].
  - now apply use.
  - apply in_prod_iff in row as [l r]. now apply parameter.
  - apply in_map_iff in row as [[[q b] c] [eq inside]]. cbn in eq. injection eq as -> ->.
    apply filter_In in inside as [here h]. apply mem_pair_In in h.
    eapply require; [exact here|now apply H].
  - apply in_flat_map in row as [[q b] [inside row]].
    apply in_map_iff in row as [r [eq edge]]. injection eq as -> ->.
    apply filter_In in inside as [here allowed].
    eapply back; [apply predecessor; exact edge|now apply H|exact allowed].
Qed.
Lemma needs_least g i xs : incl (needs g i xs) xs -> forall x, need g i x -> In x xs.
Proof.
  intros closed x H. induction H as [p a row|p a exit arg|p a b row _ IH|p q a edge _ IH allowed];
    apply closed; unfold needs; rewrite !in_app_iff.
  - now left.
  - right. left. now apply in_prod_iff.
  - right. right. left. apply in_map_iff. exists (p,a,b). split; [reflexivity|].
    apply filter_In. split; [exact row|now apply mem_pair_In].
  - right. right. right. apply in_flat_map. exists (q,a). split.
    + apply filter_In. now split.
    + apply in_map_iff. exists p. split; [reflexivity|now apply predecessor].
Qed.
Definition check_live g i :=
  RegionClosure.verify mem_pair (needs g i) (incoming g i) (definitions g) (cfg_live g).
Theorem live_iff g i : check_live g i = true <->
  forall p o, origin_live_at g p o <-> live g i p o.
Proof.
  unfold check_live. rewrite (RegionClosure.check _ mem_pair_In _ _ (needs_sound g i)
    (needs_least g i) _ _ _ (hidden g i)).
  split; [intros H p o; apply H|intros H [p o]; apply H].
Qed.

Inductive relation (g : polonius_cfg) (i : inputs) : nat * nat * nat -> Prop :=
| seed p a b : In (p,a,b) (base g i) -> relation g i (p,a,b)
| compose p a b c : relation g i (p,a,b) -> relation g i (p,b,c) -> a <> c -> relation g i (p,a,c)
| forward p q a b : relation g i (p,a,b) -> cfg_edge g p q ->
    live g i q a -> live g i q b -> relation g i (q,a,b).

Definition extend g xs (r : nat * nat * nat) :=
  let '(p,a,b) := r in
  map (fun s => (p,a,snd s))
    (filter (fun s => pair_beq (p,b) (fst s) && negb (Nat.eqb a (snd s))) xs) ++
  map (fun q => (q,a,b))
    (filter (fun q => mem_pair (q,a) (cfg_live g) && mem_pair (q,b) (cfg_live g)) (successors g p)).
Definition relations g i xs := base g i ++ flat_map (extend g xs) xs.

Lemma relations_sound g i : check_live g i = true -> forall xs,
  (forall x, In x xs -> relation g i x) -> forall x, In x (relations g i xs) -> relation g i x.
Proof.
  intros live_ok xs H [[p a] b] hit. pose proof (proj1 (live_iff g i) live_ok) as valid.
  apply in_app_or in hit as [row|row]; [now apply seed|].
  apply in_flat_map in row as [[[q c] d] [prev row]].
  apply in_app_or in row as [row|row].
  - apply in_map_iff in row as [[[s e] f] [eq inside]]. cbn in eq. injection eq as -> -> ->.
    apply filter_In in inside as [here ok].
    rewrite andb_true_iff,pair_beq_eq,negb_true_iff,Nat.eqb_neq in ok.
    cbn in ok. destruct ok as [eq diff]. injection eq as <- <-.
    eapply compose; [exact (H _ prev)|exact (H _ here)|exact diff].
  - apply in_map_iff in row as [s [eq inside]]. injection eq as -> -> ->.
    apply filter_In in inside as [edge ok].
    rewrite andb_true_iff,!mem_pair_In in ok. destruct ok as [l r].
    eapply forward; [exact (H _ prev)|now apply successor|now apply valid|now apply valid].
Qed.
Lemma relations_least g i : check_live g i = true -> forall xs,
  incl (relations g i xs) xs -> forall x, relation g i x -> In x xs.
Proof.
  intros live_ok xs closed x H. pose proof (proj1 (live_iff g i) live_ok) as valid.
  induction H as [p a b row|p a b c _ L _ R diff|p q a b _ IH edge l r];
    apply closed; apply in_or_app; [now left|right|right]; apply in_flat_map.
  - exists (p,a,b). split; [exact L|]. apply in_or_app. left. apply in_map_iff.
    exists (p,b,c). split; [reflexivity|]. apply filter_In. split; [exact R|].
    rewrite andb_true_iff,pair_beq_eq,negb_true_iff,Nat.eqb_neq. now split.
  - exists (p,a,b). split; [exact IH|]. apply in_or_app. right. apply in_map_iff.
    exists q. split; [reflexivity|]. apply filter_In. split; [now apply successor|].
    rewrite andb_true_iff,!mem_pair_In. split; now apply valid.
Qed.
Definition check_subset g i :=
  RegionClosure.verify mem_triple (relations g i) (fun _ => true) [] (cfg_subsets g).
Theorem subset_iff g i : check_live g i = true ->
  (check_subset g i = true <-> forall p a b, subset_at g p a b <-> relation g i (p,a,b)).
Proof.
  intro ok. unfold check_subset.
  rewrite (RegionClosure.check _ mem_triple_In _ _ (relations_sound g i ok)
    (relations_least g i ok) (fun _ => true) [] _ (fun _ h => False_ind _ (Bool.diff_true_false h))).
  split.
  - intros H p a b. unfold subset_at. rewrite H. tauto.
  - intros H [[p a] b]. rewrite <- H. unfold subset_at. tauto.
Qed.


(* Define the observable answers without consulting any claimed table. *)
Inductive carries (g : polonius_cfg) (i : inputs) : nat -> nat -> nat -> Prop :=
| issued p a l : issued_at g p a l -> carries g i p a l
| transfer p a b l : carries g i p a l -> relation g i (p,a,b) -> carries g i p b l
| cross p q a l : carries g i p a l -> cfg_edge g p q ->
    ~ loan_killed_at g p l -> live g i q a -> carries g i q a l.
Definition active g i p l := exists o, live g i p o /\ carries g i p o l.
Definition conflict g i p l := In (p,l) (invalidations i) /\ active g i p l.
Definition active_rows g :=
  map (fun r => (fst (fst r),snd r))
    (filter (fun r => mem_pair (fst r) (cfg_live g)) (cfg_contains g)).
Definition conflicts i rows := filter (fun r => mem_pair r rows) (invalidations i).

Section WithInputs.
Context (g : polonius_cfg) (i : inputs)
  (L : forall p a, origin_live_at g p a <-> live g i p a)
  (S : forall p a b, subset_at g p a b <-> relation g i (p,a,b)).

Lemma forward_iff p o l : LoanExit.flow g p o l <-> carries g i p o l.
Proof.
  split.
  - induction 1 as [p a l here|p a b l _ IH row|p q a l _ IH edge safe used].
    + now apply issued.
    + eapply transfer; [exact IH|now apply S].
    + eapply cross; [exact IH|exact edge|exact safe|now apply L].
  - induction 1 as [p a l here|p a b l _ IH row|p q a l _ IH edge safe used].
    + now apply LoanExit.issue.
    + eapply LoanExit.subset; [exact IH|now apply S].
    + eapply LoanExit.edge; [exact IH|exact edge|exact safe|now apply L].
Qed.
Lemma active_iff :
  (forall p o l, In (p,o,l) (cfg_contains g) <-> carries g i p o l) ->
  forall p l, In (p,l) (active_rows g) <-> active g i p l.
Proof.
  intros C p l. unfold active_rows,active. rewrite in_map_iff. split.
  - intros [[[q o] k] [eq hit]]. cbn in eq. injection eq as -> ->.
    apply filter_In in hit as [has here]. apply mem_pair_In in here.
    exists o. split; [now apply L|now apply C].
  - intros [o [here has]]. exists (p,o,l). split; [reflexivity|].
    apply filter_In. split; [now apply C|apply mem_pair_In; now apply L].
Qed.
End WithInputs.

Definition validate g i actual errors :=
  check_live g i && (check_subset g i && (LoanExit.validate g &&
    (RegionClosure.equal mem_pair actual (active_rows g) &&
     RegionClosure.equal mem_pair errors (conflicts i actual)))).
Theorem validation g i actual errors :
  validate g i actual errors = true <->
  (forall p o, origin_live_at g p o <-> live g i p o) /\
  (forall p a b, subset_at g p a b <-> relation g i (p,a,b)) /\
  (forall p o l, In (p,o,l) (cfg_contains g) <-> carries g i p o l) /\
  (forall p l, In (p,l) actual <-> active g i p l) /\
  (forall p l, In (p,l) errors <-> conflict g i p l).
Proof.
  unfold validate. rewrite !andb_true_iff, LoanExit.validation,
    !(RegionClosure.equal_iff _ mem_pair_In).
  split.
  - intros [live_ok [sub_ok [flows [loans issues]]]].
    pose proof (proj1 (live_iff _ _) live_ok) as L.
    pose proof (proj1 (subset_iff _ _ live_ok) sub_ok) as S.
    assert (C : forall p a l, In (p,a,l) (cfg_contains g) <-> carries g i p a l).
    { intros p a l. rewrite flows. now apply forward_iff. }
    assert (A : forall p l, In (p,l) actual <-> active g i p l).
    { intros p l. rewrite loans. now apply active_iff. }
    split; [exact L|]. split; [exact S|]. split; [exact C|]. split; [exact A|].
    intros p l. unfold conflict. rewrite issues. unfold conflicts. rewrite filter_In,mem_pair_In,A. reflexivity.
  - intros [L [S [C [A I]]]].
    pose proof (proj2 (live_iff _ _) L) as ok.
    split; [exact ok|]. split; [now apply (subset_iff _ _ ok)|]. split.
    + intros p a l. now rewrite C,(forward_iff g i L S).
    + split; intros [p l].
      * rewrite A. symmetry. now apply active_iff.
      * unfold conflicts. rewrite I,filter_In,mem_pair_In,A. reflexivity.
Qed.
End Region.

Module RegionDiagnostics.
Import Region.

(* Use the source universal origin as a flow label. These labels have no
   loan kills. A declared bound travels through the declarations alone. *)
Definition universal g i :=
  {| cfg_entry := cfg_entry g; cfg_nodes := cfg_nodes g; cfg_exits := cfg_exits g;
     cfg_issues := flat_map (fun n => map (fun u => (cn_point n,u,u)) (params i ++ fresh i)) (cfg_nodes g);
     cfg_subsets := cfg_subsets g; cfg_live := cfg_live g;
     cfg_kills := []; cfg_contains := [] |}.
Definition assumptions i :=
  {| cfg_entry := 0; cfg_nodes := []; cfg_exits := [];
     cfg_issues := map (fun u => (0,u,u)) (params i);
     cfg_subsets := map (fun ab => (0,fst ab,snd ab)) (declared i);
     cfg_live := []; cfg_kills := []; cfg_contains := [] |}.
Definition solution g :=
  match LoanSaturation.saturate g (LoanSaturation.budget g) with
  | Some xs => xs
  | None => []
  end.
Lemma solution_iff g p d s : In (p,d,s) (solution g) <-> polonius_flow g p d s.
Proof.
  unfold solution. destruct (LoanSaturation.terminates g) as [xs [exact enough]].
  rewrite enough by lia. apply exact.
Qed.
Definition undeclared g i p d s :=
  polonius_flow (universal g i) p d s /\ s <> d /\ In d (params i) /\
  In s (params i) /\ ~ polonius_flow (assumptions i) 0 d s.
Definition escape g i p d s :=
  (polonius_flow (universal g i) p d s /\ s <> d /\ In d (params i) /\ In s (fresh i)) \/
  (d = s /\ In (p,s) (outside i) /\ origin_live_at g p s).

Definition has (x : nat) := existsb (Nat.eqb x).
Lemma has_iff x xs : has x xs = true <-> In x xs.
Proof.
  unfold has. rewrite existsb_exists. split.
  - intros [y [hit eq]]. now apply Nat.eqb_eq in eq; subst.
  - intro hit. exists x. split; [assumption|apply Nat.eqb_refl].
Qed.
Definition reaches g i src :=
  filter (fun r => negb (Nat.eqb (snd r) (snd (fst r))) &&
    has (snd (fst r)) (params i) && has (snd r) src) (solution (universal g i)).
Lemma reaches_iff g i src p d s :
  In (p,d,s) (reaches g i src) <->
  polonius_flow (universal g i) p d s /\ s <> d /\ In d (params i) /\ In s src.
Proof.
  unfold reaches. rewrite filter_In,solution_iff,!andb_true_iff,negb_true_iff,Nat.eqb_neq,!has_iff.
  cbn [fst snd]. tauto.
Qed.
Definition outlives_rows g i :=
  filter (fun r => negb (mem_triple (0,snd (fst r),snd r) (solution (assumptions i))))
    (reaches g i (params i)).
Definition escape_rows g i :=
  reaches g i (fresh i) ++
  map (fun x => (fst x,snd x,snd x)) (filter (fun x => mem_pair x (cfg_live g)) (outside i)).
Lemma outlives_iff g i p d s : In (p,d,s) (outlives_rows g i) <-> undeclared g i p d s.
Proof.
  unfold outlives_rows,undeclared.
  rewrite filter_In,reaches_iff,negb_true_iff,<- not_true_iff_false,mem_triple_In,solution_iff.
  cbn [fst snd]. tauto.
Qed.
Lemma escape_iff g i p d s : In (p,d,s) (escape_rows g i) <-> escape g i p d s.
Proof.
  unfold escape_rows,escape. rewrite in_app_iff,reaches_iff,in_map_iff. split.
  - intros [H|[[q o] [eq hit]]]; [now left|right].
    cbn in eq. injection eq as -> -> eq. subst s. apply filter_In in hit as [here live].
    split; [reflexivity|]. split; [assumption|now apply mem_pair_In].
  - intros [H|[-> [here live]]]; [now left|right].
    exists (p,s). split; [reflexivity|]. apply filter_In. split; [assumption|now apply mem_pair_In].
Qed.

Definition validate g i bad leaks :=
  RegionClosure.equal mem_triple bad (outlives_rows g i) &&
  RegionClosure.equal mem_triple leaks (escape_rows g i).
Theorem validation g i bad leaks :
  validate g i bad leaks = true <->
  (forall p d s, In (p,d,s) bad <-> undeclared g i p d s) /\
  (forall p d s, In (p,d,s) leaks <-> escape g i p d s).
Proof.
  unfold validate. rewrite andb_true_iff,!(RegionClosure.equal_iff _ mem_triple_In).
  split.
  - intros [H K]. split; intros p d s; [rewrite H; apply outlives_iff|rewrite K; apply escape_iff].
  - intros [H K]. split; intros [[p d] s]; [rewrite H,outlives_iff|rewrite K,escape_iff]; reflexivity.
Qed.
End RegionDiagnostics.

Module RegionQueries.
Import Region RegionDiagnostics.

(* Check both answers of [can_outlive](../toolchain/regions.py#RegionSolution)
   for every point and every pair of declared origins. *)
Definition origins i := params i ++ locals i ++ fresh i.
Definition permits g i p s d :=
  In p (map cn_point (cfg_nodes g)) /\ In s (origins i) /\ In d (origins i) /\
  (s = d \/ (relation g i (p,s,d) /\ ~ undeclared g i p d s /\ ~ escape g i p d s)).
Definition answers g i bad leaks :=
  filter (fun row =>
    let '(p,s,d) := row in
    (s =? d) || (mem_triple (p,s,d) (cfg_subsets g) &&
      negb (mem_triple (p,d,s) bad) && negb (mem_triple (p,d,s) leaks)))
    (list_prod (list_prod (map cn_point (cfg_nodes g)) (origins i)) (origins i)).

Theorem queries g i bad leaks actual :
  (forall p s d, subset_at g p s d <-> relation g i (p,s,d)) ->
  (forall p d s, In (p,d,s) bad <-> undeclared g i p d s) ->
  (forall p d s, In (p,d,s) leaks <-> escape g i p d s) ->
  (RegionClosure.equal mem_triple actual (answers g i bad leaks) = true <->
   forall p s d, In (p,s,d) actual <-> permits g i p s d).
Proof.
  intros S U E.
  assert (exact : forall p s d, In (p,s,d) (answers g i bad leaks) <-> permits g i p s d).
  { intros p s d. unfold answers,permits.
    rewrite filter_In,!in_prod_iff,orb_true_iff,Nat.eqb_eq,!andb_true_iff,!negb_true_iff,
      <- !not_true_iff_false,!mem_triple_In,<- S,<- U,<- E. unfold subset_at. tauto. }
  rewrite (RegionClosure.equal_iff _ mem_triple_In). split.
  - intros H p s d. rewrite H. apply exact.
  - intros H [[p s] d]. rewrite H,exact. reflexivity.
Qed.
End RegionQueries.
