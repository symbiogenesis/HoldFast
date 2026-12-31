(* SPDX-License-Identifier: Apache-2.0 *)

(* A proof-term fragment for the [map replay](../../docs/tooling/map-replay.md).
   Free indices denote naturals. Only proof variables use de Bruijn indices.
   Conversion folds ground addition and respects every formula constructor. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Sorting.Permutation Strings.Byte Lia.
Import ListNotations.

Module MiniCore.

Inductive index : Type :=
| Name (n : nat)
| Lit (n : nat)
| Plus (x y : index).

Inductive formula : Type :=
| Bot
| Atom (n : nat)
| Equal (x y : index)
| Arrow (a b : formula).

Inductive term : Type :=
| Ref (n : nat)
| Lam (a : formula) (body : term)
| App (f x : term)
| Bind (x body : term)
| Refl (x : index)
| Sym (p : term)
| Chain (p q : term)
| AddCongr (p q : term)
| Absurd (a : formula) (p : term).

(* The specification does not appeal to the normalizer, equality tests or
   inference. Open additions only reduce when both operands reduce to literals. *)
Inductive Equiv : index -> index -> Prop :=
| EId : forall x, Equiv x x
| ERev : forall x y, Equiv x y -> Equiv y x
| EChain : forall x y z, Equiv x y -> Equiv y z -> Equiv x z
| EPlus : forall a b x y, Equiv a x -> Equiv b y -> Equiv (Plus a b) (Plus x y)
| EFold : forall i j, Equiv (Plus (Lit i) (Lit j)) (Lit (i + j)).

Inductive Conv : formula -> formula -> Prop :=
| CBot : Conv Bot Bot
| CAtom : forall n, Conv (Atom n) (Atom n)
| CEqual : forall a b x y, Equiv a x -> Equiv b y -> Conv (Equal a b) (Equal x y)
| CArrow : forall a b x y, Conv a x -> Conv b y -> Conv (Arrow a b) (Arrow x y).

Inductive Derives : list formula -> term -> formula -> Prop :=
| DRef : forall g n a, nth_error g n = Some a -> Derives g (Ref n) a
| DLam : forall g a p b, Derives (a :: g) p b -> Derives g (Lam a p) (Arrow a b)
| DApp : forall g f p a b c, Derives g f (Arrow a b) -> Derives g p c ->
    Conv a c -> Derives g (App f p) b
| DBind : forall g p q a b, Derives g p a -> Derives (a :: g) q b ->
    Derives g (Bind p q) b
| DRefl : forall g x, Derives g (Refl x) (Equal x x)
| DSym : forall g p x y, Derives g p (Equal x y) -> Derives g (Sym p) (Equal y x)
| DChain : forall g p q x y u z, Derives g p (Equal x y) ->
    Derives g q (Equal u z) -> Equiv y u -> Derives g (Chain p q) (Equal x z)
| DAdd : forall g p q x y u v, Derives g p (Equal x y) ->
    Derives g q (Equal u v) -> Derives g (AddCongr p q) (Equal (Plus x u) (Plus y v))
| DAbsurd : forall g a p, Derives g p Bot -> Derives g (Absurd a p) a.

Definition HasType (g : list formula) (t : term) (a : formula) : Prop :=
  exists b, Derives g t b /\ Conv b a.

Definition fold_add (x y : index) : index :=
  match x, y with
  | Lit n, Lit m => Lit (n + m)
  | _, _ => Plus x y
  end.

Fixpoint normal (x : index) : index :=
  match x with
  | Plus a b => fold_add (normal a) (normal b)
  | _ => x
  end.

Lemma normal_related : forall x, Equiv x (normal x).
Proof.
  induction x as [n|n|x IHx y IHy]; cbn; try apply EId.
  eapply EChain; [exact (EPlus _ _ _ _ IHx IHy) |].
  destruct (normal x), (normal y); cbn; first [apply EId | apply EFold].
Qed.

Theorem normal_exact : forall x y, Equiv x y <-> normal x = normal y.
Proof.
  intros x y. split.
  - intro H. induction H; cbn; congruence.
  - intro H. eapply EChain; [apply normal_related |].
    rewrite H. apply ERev, normal_related.
Qed.

Definition index_dec (x y : index) : {x = y} + {x <> y}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Definition formula_dec (a b : formula) : {a = b} + {a <> b}.
Proof. decide equality; first [apply index_dec | apply Nat.eq_dec]. Defined.

Definition index_equal (nf : index -> index) (x y : index) : bool :=
  if index_dec (nf x) (nf y) then true else false.

Definition same_index := index_equal normal.

Lemma same_index_spec : forall x y, same_index x y = true <-> Equiv x y.
Proof.
  intros x y. rewrite normal_exact. unfold same_index, index_equal.
  destruct (index_dec (normal x) (normal y)); intuition discriminate.
Qed.

Fixpoint compare_with (eq : index -> index -> bool) (a b : formula) : bool :=
  match a, b with
  | Bot, Bot => true
  | Atom n, Atom m => n =? m
  | Equal x y, Equal u v => eq x u && eq y v
  | Arrow x y, Arrow u v => compare_with eq x u && compare_with eq y v
  | _, _ => false
  end.

Definition compare_types := compare_with same_index.

Theorem conversion_exact : forall a b, compare_types a b = true <-> Conv a b.
Proof.
  unfold compare_types. induction a; destruct b; cbn [compare_with];
    try solve [split; [discriminate | inversion 1]].
  - split; [constructor | reflexivity].
  - rewrite Nat.eqb_eq. split; [intros ->; constructor | inversion 1; reflexivity].
  - rewrite andb_true_iff, !same_index_spec.
    split; [intros [H K]; constructor; assumption | inversion 1; auto].
  - rewrite andb_true_iff, IHa1, IHa2.
    split; [intros [H K]; constructor; assumption | inversion 1; auto].
Qed.

(* The shortcut avoids reducing the indices of identical formulas. *)
Definition fast_compare (a b : formula) : bool :=
  if formula_dec a b then true else compare_types a b.

Lemma fast_compare_exact : forall a b, fast_compare a b = compare_types a b.
Proof.
  intros a b. unfold fast_compare. destruct (formula_dec a b) as [->|]; [|reflexivity].
  symmetry. apply conversion_exact. induction b; constructor; auto using EId.
Qed.

Fixpoint infer (cmp : formula -> formula -> bool) (g : list formula) (p : term)
  : option formula :=
  match p with
  | Ref n => nth_error g n
  | Lam a body => option_map (Arrow a) (infer cmp (a :: g) body)
  | App f x =>
      match infer cmp g f, infer cmp g x with
      | Some (Arrow a b), Some c => if cmp a c then Some b else None
      | _, _ => None
      end
  | Bind x body =>
      match infer cmp g x with
      | Some a => infer cmp (a :: g) body
      | None => None
      end
  | Refl x => Some (Equal x x)
  | Sym t =>
      match infer cmp g t with
      | Some (Equal x y) => Some (Equal y x)
      | _ => None
      end
  | Chain t u =>
      match infer cmp g t, infer cmp g u with
      | Some (Equal x y), Some (Equal z w) => if same_index y z then Some (Equal x w) else None
      | _, _ => None
      end
  | AddCongr t u =>
      match infer cmp g t, infer cmp g u with
      | Some (Equal x y), Some (Equal z w) => Some (Equal (Plus x z) (Plus y w))
      | _, _ => None
      end
  | Absurd a t =>
      match infer cmp g t with
      | Some Bot => Some a
      | _ => None
      end
  end.

Lemma infer_sound : forall p g a, infer compare_types g p = Some a -> Derives g p a.
Proof.
  induction p; intros g r H; cbn in H.
  - constructor. exact H.
  - destruct (infer _ _ p) as [b|] eqn:E; inversion H; subst. constructor. now apply IHp.
  - destruct (infer _ _ p1) as [[| | |a b]|] eqn:E; try discriminate.
    destruct (infer _ _ p2) as [c|] eqn:F; try discriminate.
    destruct (compare_types a c) eqn:K; inversion H; subst.
    eapply DApp; [apply IHp1; exact E | apply IHp2; exact F | now apply conversion_exact].
  - destruct (infer _ _ p1) as [a|] eqn:E; try discriminate.
    eapply DBind; [apply IHp1; exact E | now apply IHp2].
  - inversion H; subst. constructor.
  - destruct (infer _ _ p) as [[| |x y|]|] eqn:E; inversion H; subst.
    constructor. now apply IHp.
  - destruct (infer _ _ p1) as [[| |x y|]|] eqn:E; try discriminate.
    destruct (infer _ _ p2) as [[| |u z|]|] eqn:F; try discriminate.
    destruct (same_index y u) eqn:K; inversion H; subst.
    eapply DChain; [apply IHp1; exact E | apply IHp2; exact F | now apply same_index_spec].
  - destruct (infer _ _ p1) as [[| |x y|]|] eqn:E; try discriminate.
    destruct (infer _ _ p2) as [[| |u z|]|] eqn:F; inversion H; subst.
    constructor; [now apply IHp1 | now apply IHp2].
  - destruct (infer _ _ p) as [[| | |]|] eqn:E; inversion H; subst.
    constructor. now apply IHp.
Qed.

Lemma infer_complete : forall g p a, Derives g p a -> infer compare_types g p = Some a.
Proof.
  intros g p a H. induction H; cbn; try rewrite IHDerives; try rewrite IHDerives1;
    try rewrite IHDerives2; try reflexivity.
  - assumption.
  - now rewrite (proj2 (conversion_exact _ _) H1).
  - now rewrite (proj2 (same_index_spec _ _) H1).
Qed.

Definition checks (cmp : formula -> formula -> bool) (g : list formula)
  (p : term) (a : formula) : bool :=
  match infer cmp g p with
  | Some b => cmp b a
  | None => false
  end.

Theorem checker_exact : forall g p a, checks compare_types g p a = true <-> HasType g p a.
Proof.
  intros g p a. unfold checks, HasType. split.
  - destruct (infer compare_types g p) as [b|] eqn:E; [|discriminate].
    intro H. exists b. split; [now apply infer_sound | now apply conversion_exact].
  - intros [b [D C]]. rewrite (infer_complete _ _ _ D). now apply conversion_exact.
Qed.

Lemma checks_ext : forall cmp, (forall a b, cmp a b = compare_types a b) ->
  forall g p a, checks cmp g p a = checks compare_types g p a.
Proof.
  intros cmp E.
  assert (H : forall p g, infer cmp g p = infer compare_types g p).
  { induction p; intro g; cbn; try rewrite IHp; try rewrite IHp1; try rewrite IHp2;
      try reflexivity.
    - destruct (infer compare_types g p1) as [[| | |a b]|]; try reflexivity.
      destruct (infer compare_types g p2); [rewrite E |]; reflexivity.
    - destruct (infer compare_types g p1); [apply IHp2 | reflexivity]. }
  intros g p a. unfold checks. rewrite H.
  destruct (infer compare_types g p); [apply E | reflexivity].
Qed.

Theorem optimization_exact : forall g p a, checks fast_compare g p a = checks compare_types g p a.
Proof. apply checks_ext, fast_compare_exact. Qed.

(* Both caches contain completed results. Their types distinguish a normal
   index from a conversion verdict. A false verdict is a reusable answer. *)
Section Memo.
  Context {K V : Type}.
  Context (dec : forall x y : K, {x = y} + {x <> y}).

  Fixpoint lookup (c : list (K * V)) (k : K) : option V :=
    match c with
    | [] => None
    | (x, v) :: tail => if dec k x then Some v else lookup tail k
    end.

  Definition ValidCache (f : K -> V) (c : list (K * V)) :=
    forall k v, In (k, v) c -> v = f k.

  Lemma lookup_in : forall c k v, lookup c k = Some v -> In (k, v) c.
  Proof.
    intros c k v H. induction c as [|[x u] tail IH]; cbn in *; [discriminate |].
    destruct (dec k x) as [->|]; [inversion H; now left | auto].
  Qed.

  Theorem hit_exact : forall f c k v,
    ValidCache f c -> lookup c k = Some v -> v = f k.
  Proof. intros f c k v C H. now apply C, lookup_in. Qed.

  Definition memo (run : K -> V) (c : list (K * V)) (k : K) :=
    match lookup c k with
    | Some v => (v, c)
    | None => let v := run k in (v, (k, v) :: c)
    end.

  Theorem memo_exact : forall f run c k,
    ValidCache f c -> (forall x, run x = f x) ->
    let '(v, next) := memo run c k in
    v = f k /\ ValidCache f next /\ incl c next /\ lookup next k = Some v.
  Proof.
    intros f run c k C E. unfold memo. destruct (lookup c k) eqn:H.
    - split; [eapply hit_exact; eauto |]. auto using incl_refl.
    - split; [apply E |]. split.
      + intros x y [Hxy|Hxy]; [inversion Hxy; subst; apply E | now apply C].
      + split; [apply incl_tl, incl_refl |]. cbn. destruct (dec k k); congruence.
  Qed.
End Memo.

(* A table may be cleared once per declaration, on a completed miss.
   Each table has its own flag. A full second table still answers hits. *)
Section Bounded.
  Context {K V : Type}.
  Context (dec : forall x y : K, {x = y} + {x <> y}).
  Context (run : K -> option V) (cap : nat).

  Definition bounded_memo (c : list (K * V)) (spent : bool) (k : K) :=
    match lookup dec c k with
    | Some v => (Some v, c, spent)
    | None =>
        match run k with
        | None => (None, c, spent)
        | Some v =>
            if Nat.ltb (length c) cap then (Some v, (k, v) :: c, spent)
            else if spent || Nat.eqb cap 0 then (Some v, c, spent)
            else (Some v, [(k, v)], true)
        end
    end.

  Definition Table (c : list (K * V)) :=
    length c <= cap /\ forall k v, In (k, v) c -> run k = Some v.

  Theorem bounded_memo_exact : forall c spent k, Table c ->
    let '(answer, next, used) := bounded_memo c spent k in
    answer = run k /\ Table next /\ (spent = true -> used = true) /\
    (answer = None -> next = c /\ used = spent).
  Proof.
    intros c spent k [B C]. unfold bounded_memo. destruct (lookup dec c k) as [v|] eqn:H.
    - apply lookup_in in H. rewrite (C k v H). unfold Table. intuition discriminate.
    - destruct (run k) as [v|] eqn:R; [|unfold Table; auto].
      destruct (Nat.ltb (length c) cap) eqn:L.
      + apply Nat.ltb_lt in L. split; [reflexivity |]. split; [|intuition discriminate].
        split; [exact L |]. intros x y [E|E]; [inversion E; subst; exact R | now apply C].
      + destruct (spent || Nat.eqb cap 0) eqn:D; [unfold Table; intuition discriminate |].
        apply orb_false_iff in D as [_ P]. apply Nat.eqb_neq in P.
        split; [reflexivity |]. split; [|intuition discriminate].
        split; [destruct cap; [contradiction | apply le_n_S, Nat.le_0_l] |].
        intros x y [E|[]]. inversion E; subst. exact R.
  Qed.

  Fixpoint bounded_trace c spent (keys : list K) : list (option V) :=
    match keys with
    | [] => []
    | k :: ks =>
        let '(answer, next, used) := bounded_memo c spent k in
        answer :: bounded_trace next used ks
    end.

  Theorem bounded_trace_exact : forall keys c spent, Table c ->
    bounded_trace c spent keys = map run keys.
  Proof.
    induction keys as [|k ks IH]; intros c spent C; [reflexivity |].
    cbn [bounded_trace map]. pose proof (bounded_memo_exact c spent k C) as H.
    destruct (bounded_memo c spent k) as [[answer next] used].
    destruct H as [-> [N _]]. now rewrite IH.
  Qed.
End Bounded.

Definition reduce_index := memo index_dec normal.

Theorem reduction_reuse : forall c x, ValidCache normal c ->
  let '(y, next) := reduce_index c x in
  y = normal x /\ ValidCache normal next /\ incl c next /\ lookup index_dec next x = Some y.
Proof. intros c x H. apply memo_exact; auto. Qed.

Definition pair_dec (a b : formula * formula) : {a = b} + {a <> b}.
Proof. decide equality; apply formula_dec. Defined.

Definition compare_pair (p : formula * formula) := compare_types (fst p) (snd p).
Definition with_indices (c : list (index * index)) (p : formula * formula) :=
  compare_with (index_equal (fun x => fst (reduce_index c x))) (fst p) (snd p).

Lemma with_indices_exact : forall c, ValidCache normal c ->
  forall p, with_indices c p = compare_pair p.
Proof.
  intros c C [a b]. unfold with_indices, compare_pair, compare_types. cbn [fst snd].
  assert (E : forall x y, index_equal (fun z => fst (reduce_index c z)) x y = same_index x y).
  { assert (R : forall z, fst (reduce_index c z) = normal z).
    { intro z. pose proof (reduction_reuse c z C) as H. destruct (reduce_index c z). exact (proj1 H). }
    intros x y. unfold index_equal, same_index. now rewrite !R. }
  revert b. induction a; destruct b; cbn [compare_with]; try reflexivity.
  - now rewrite !E.
  - now rewrite IHa1, IHa2.
Qed.

Definition compare_memo n := memo pair_dec (with_indices n).

Theorem conversion_reuse : forall n c a b,
  ValidCache normal n -> ValidCache compare_pair c ->
  let '(v, next) := compare_memo n c (a, b) in
  (v = true <-> Conv a b) /\ ValidCache compare_pair next /\ incl c next /\
    lookup pair_dec next (a, b) = Some v.
Proof.
  intros n c a b N C. unfold compare_memo.
  pose proof (memo_exact pair_dec _ _ c (a, b) C (with_indices_exact n N)) as H.
  destruct (memo _ _ _ _) as [v next]. destruct H as [-> H].
  split; [apply conversion_exact | exact H].
Qed.

Definition cached_compare n c a b := fst (compare_memo n c (a, b)).

Definition bounded_compare cap n c spent a b :=
  let '(answer, _, _) := bounded_memo pair_dec
    (fun p => Some (with_indices n p)) cap c spent (a, b) in
  match answer with Some v => v | None => false end.

Theorem bounded_checker_exact : forall cap n c spent,
  ValidCache normal n -> ValidCache compare_pair c -> length c <= cap ->
  forall g p a, checks (bounded_compare cap n c spent) g p a = checks compare_types g p a.
Proof.
  intros cap n c spent N C B. apply checks_ext. intros a b.
  assert (T : Table (fun p => Some (with_indices n p)) cap c).
  { split; [exact B |]. intros k v H. now rewrite (with_indices_exact n N), (C k v H). }
  pose proof (bounded_memo_exact pair_dec _ cap c spent (a, b) T) as H.
  unfold bounded_compare. destruct (bounded_memo _ _ _ _ _ _) as [[answer next] used].
  rewrite (proj1 H). apply with_indices_exact, N.
Qed.

Theorem cached_checker_exact : forall n c,
  ValidCache normal n -> ValidCache compare_pair c ->
  forall g p a, checks (cached_compare n c) g p a = checks compare_types g p a.
Proof.
  intros n c N C. apply checks_ext. intros a b. unfold cached_compare, compare_memo.
  pose proof (memo_exact pair_dec _ _ c (a, b) C (with_indices_exact n N)) as H.
  destruct (memo _ _ _ _). exact (proj1 H).
Qed.

Example reuse_both_answers :
  let x := Plus (Lit 2) (Lit 3) in
  let a := Equal x (Name 0) in
  let b := Equal (Lit 5) (Name 0) in
  let n := snd (reduce_index [] x) in
  let c := snd (compare_memo n [] (a, b)) in
  let d := snd (compare_memo n c (a, Bot)) in
  compare_memo n d (a, b) = (true, d) /\ compare_memo n d (a, Bot) = (false, d) /\
    checks (cached_compare n d) [] (Lam a (Ref 0)) (Arrow a b) = true.
Proof. repeat split. Qed.

Fixpoint value (rho : nat -> nat) (x : index) : nat :=
  match x with
  | Name n => rho n
  | Lit n => n
  | Plus x y => value rho x + value rho y
  end.

Fixpoint holds (rho : nat -> nat) (sigma : nat -> Prop) (a : formula) : Prop :=
  match a with
  | Bot => False
  | Atom n => sigma n
  | Equal x y => value rho x = value rho y
  | Arrow b c => holds rho sigma b -> holds rho sigma c
  end.

Lemma equiv_value : forall x y, Equiv x y -> forall rho, value rho x = value rho y.
Proof.
  intros x y H. induction H; intro rho; cbn; try reflexivity.
  - symmetry; auto.
  - transitivity (value rho y); auto.
  - now rewrite IHEquiv1, IHEquiv2.
Qed.

Lemma conv_holds : forall a b, Conv a b ->
  forall rho sigma, holds rho sigma a <-> holds rho sigma b.
Proof.
  intros a b H. induction H; intros rho sigma; cbn; try reflexivity.
  - now rewrite (equiv_value _ _ H), (equiv_value _ _ H0).
  - now rewrite IHConv1, IHConv2.
Qed.

Theorem model_sound : forall g p a, Derives g p a ->
  forall rho sigma, Forall (holds rho sigma) g -> holds rho sigma a.
Proof.
  intros g p a D. induction D; intros rho sigma G; cbn.
  - rewrite Forall_forall in G. apply G. eapply nth_error_In. exact H.
  - intro H. apply IHD. now constructor.
  - apply (IHD1 rho sigma G). apply (proj2 (conv_holds _ _ H rho sigma)). now apply IHD2.
  - apply IHD2. constructor; [now apply IHD1 | exact G].
  - reflexivity.
  - symmetry; exact (IHD rho sigma G).
  - transitivity (value rho y); [exact (IHD1 rho sigma G) |].
    rewrite (equiv_value _ _ H). exact (IHD2 rho sigma G).
  - f_equal; [exact (IHD1 rho sigma G) | exact (IHD2 rho sigma G)].
  - exact (False_rect _ (IHD rho sigma G)).
Qed.

Theorem accepted_valid : forall p a, checks fast_compare [] p a = true ->
  forall rho sigma, holds rho sigma a.
Proof.
  intros p a. rewrite optimization_exact, checker_exact.
  intros [b [D C]] rho sigma. apply (proj1 (conv_holds _ _ C rho sigma)).
  apply (model_sound _ _ _ D). constructor.
Qed.

Theorem consistency : forall p, checks fast_compare [] p Bot = false.
Proof.
  intro p. destruct (checks fast_compare [] p Bot) eqn:E; [|reflexivity].
  exact (False_rect _ (accepted_valid _ _ E (fun _ => 0) (fun _ => False))).
Qed.

(* A prefix stream of natural words. Tags 0 through 15 are instructions.
   Larger words encode operands. Reading right to left makes a single pass,
   with underflow, wrong sorts and surplus stack entries refused. *)
Inductive item : Type :=
| Number (n : nat)
| Idx (x : index)
| Ty (a : formula)
| ProofTerm (p : term).

Definition step (tag : nat) (s : list item) : option (list item) :=
  match tag, s with
  | 0, Number n :: r => Some (Idx (Name n) :: r)
  | 1, Number n :: r => Some (Idx (Lit n) :: r)
  | 2, Idx x :: Idx y :: r => Some (Idx (Plus x y) :: r)
  | 3, r => Some (Ty Bot :: r)
  | 4, Number n :: r => Some (Ty (Atom n) :: r)
  | 5, Idx x :: Idx y :: r => Some (Ty (Equal x y) :: r)
  | 6, Ty a :: Ty b :: r => Some (Ty (Arrow a b) :: r)
  | 7, Number n :: r => Some (ProofTerm (Ref n) :: r)
  | 8, Ty a :: ProofTerm p :: r => Some (ProofTerm (Lam a p) :: r)
  | 9, ProofTerm f :: ProofTerm x :: r => Some (ProofTerm (App f x) :: r)
  | 10, ProofTerm x :: ProofTerm p :: r => Some (ProofTerm (Bind x p) :: r)
  | 11, Idx x :: r => Some (ProofTerm (Refl x) :: r)
  | 12, ProofTerm p :: r => Some (ProofTerm (Sym p) :: r)
  | 13, ProofTerm p :: ProofTerm q :: r => Some (ProofTerm (Chain p q) :: r)
  | 14, ProofTerm p :: ProofTerm q :: r => Some (ProofTerm (AddCongr p q) :: r)
  | 15, Ty a :: ProofTerm p :: r => Some (ProofTerm (Absurd a p) :: r)
  | _, _ => if tag <? 16 then None else Some (Number (tag - 16) :: s)
  end.

Fixpoint read_words (w : list nat) : option (list item) :=
  match w with
  | [] => Some []
  | tag :: rest =>
      match read_words rest with
      | Some s => step tag s
      | None => None
      end
  end.

Fixpoint put_index (x : index) (rest : list nat) : list nat :=
  match x with
  | Name n => 0 :: (16 + n) :: rest
  | Lit n => 1 :: (16 + n) :: rest
  | Plus a b => 2 :: put_index a (put_index b rest)
  end.

Fixpoint put_type (a : formula) (rest : list nat) : list nat :=
  match a with
  | Bot => 3 :: rest
  | Atom n => 4 :: (16 + n) :: rest
  | Equal x y => 5 :: put_index x (put_index y rest)
  | Arrow b c => 6 :: put_type b (put_type c rest)
  end.

Fixpoint put_term (p : term) (rest : list nat) : list nat :=
  match p with
  | Ref n => 7 :: (16 + n) :: rest
  | Lam a t => 8 :: put_type a (put_term t rest)
  | App t u => 9 :: put_term t (put_term u rest)
  | Bind t u => 10 :: put_term t (put_term u rest)
  | Refl x => 11 :: put_index x rest
  | Sym t => 12 :: put_term t rest
  | Chain t u => 13 :: put_term t (put_term u rest)
  | AddCongr t u => 14 :: put_term t (put_term u rest)
  | Absurd a t => 15 :: put_type a (put_term t rest)
  end.

Lemma read_index : forall x tail s, read_words tail = Some s ->
  read_words (put_index x tail) = Some (Idx x :: s).
Proof.
  induction x; intros tail s H; cbn [put_index read_words].
  - rewrite H. destruct n; reflexivity.
  - rewrite H. destruct n; reflexivity.
  - now rewrite (IHx1 _ _ (IHx2 _ _ H)).
Qed.

Lemma read_type : forall a tail s, read_words tail = Some s ->
  read_words (put_type a tail) = Some (Ty a :: s).
Proof.
  induction a; intros tail s H; cbn [put_type read_words].
  - now rewrite H.
  - rewrite H. destruct n; reflexivity.
  - now rewrite (read_index x _ _ (read_index y _ _ H)).
  - now rewrite (IHa1 _ _ (IHa2 _ _ H)).
Qed.

Lemma read_term : forall p tail s, read_words tail = Some s ->
  read_words (put_term p tail) = Some (ProofTerm p :: s).
Proof.
  induction p; intros tail s H; cbn [put_term read_words].
  - rewrite H. destruct n; reflexivity.
  - now rewrite (read_type a _ _ (IHp _ _ H)).
  - now rewrite (IHp1 _ _ (IHp2 _ _ H)).
  - now rewrite (IHp1 _ _ (IHp2 _ _ H)).
  - now rewrite (read_index x _ _ H).
  - now rewrite (IHp _ _ H).
  - now rewrite (IHp1 _ _ (IHp2 _ _ H)).
  - now rewrite (IHp1 _ _ (IHp2 _ _ H)).
  - now rewrite (read_type a _ _ (IHp _ _ H)).
Qed.

Definition encode (a : formula) (p : term) := put_type a (put_term p []).

Definition decode (w : list nat) : option (formula * term) :=
  match read_words w with
  | Some [Ty a; ProofTerm p] =>
      if list_eq_dec Nat.eq_dec w (encode a p) then Some (a, p) else None
  | _ => None
  end.

Theorem round_trip : forall a p, decode (encode a p) = Some (a, p).
Proof.
  intros a p. unfold decode.
  assert (H : read_words (encode a p) = Some [Ty a; ProofTerm p]).
  { apply read_type, read_term. reflexivity. }
  rewrite H. destruct (list_eq_dec Nat.eq_dec (encode a p) (encode a p)); congruence.
Qed.

Theorem canonical : forall w a p, decode w = Some (a, p) -> w = encode a p.
Proof.
  intros w a p. unfold decode.
  destruct (read_words w) as [[|[| |b|] [|[| | |q] [|]]]|]; try discriminate.
  destruct (list_eq_dec Nat.eq_dec w (encode b q)); inversion 1; subst; reflexivity.
Qed.

Theorem encode_injective : forall a p b q, encode a p = encode b q -> a = b /\ p = q.
Proof.
  intros a p b q E. pose proof (round_trip a p) as H.
  rewrite E, round_trip in H. inversion H. auto.
Qed.

(* Pin the reviewed statement by syntax before comparing the inferred type.
   Two convertible claims can still refer to different source operations. *)
Definition replay (expected : formula) (w : list nat) : bool :=
  match decode w with
  | Some (a, p) => if formula_dec a expected then checks fast_compare [] p a else false
  | None => false
  end.

Theorem replay_exact : forall a w, replay a w = true <->
  exists p, w = encode a p /\ HasType [] p a.
Proof.
  intros a w. unfold replay. split.
  - destruct (decode w) as [[b p]|] eqn:E; [|discriminate].
    destruct (formula_dec b a) as [->|]; [|discriminate].
    rewrite optimization_exact, checker_exact. intro D.
    exists p. split; [now apply canonical | exact D].
  - intros [p [-> D]]. rewrite round_trip. destruct (formula_dec a a); [|contradiction].
    now rewrite optimization_exact, checker_exact.
Qed.

Theorem replay_valid : forall a w, replay a w = true ->
  forall rho sigma, holds rho sigma a.
Proof.
  intros a w H. apply replay_exact in H as [p [_ D]].
  apply (accepted_valid p). now rewrite optimization_exact, checker_exact.
Qed.

(* Values below 255 take one byte. Each leading 255 adds 255 to the
   following word, so an unbounded operand needs no target integer casts. *)
Definition low_byte (n : nat) :=
  match Byte.of_nat (n mod 255) with Some b => b | None => Byte.x00 end.

Definition put_word (n : nat) (tail : list byte) :=
  repeat Byte.xff (n / 255) ++ low_byte n :: tail.

Definition pack (w : list nat) := fold_right put_word [] w.

Fixpoint unpack (bs : list byte) : option (list nat) :=
  match bs with
  | [] => Some []
  | b :: rest =>
      match unpack rest with
      | None => None
      | Some ns =>
          if Byte.to_nat b =? 255 then
            match ns with
            | [] => None
            | n :: tail => Some ((255 + n) :: tail)
            end
          else Some (Byte.to_nat b :: ns)
      end
  end.

Lemma low_byte_exact : forall n, Byte.to_nat (low_byte n) = n mod 255.
Proof.
  intro n. unfold low_byte. destruct (Byte.of_nat (n mod 255)) as [b|] eqn:E.
  - now apply Byte.to_of_nat.
  - apply Byte.of_nat_None_iff in E.
    exfalso. apply (Nat.lt_asymm _ _ E), Nat.mod_upper_bound. discriminate.
Qed.

Lemma unpack_prefix : forall k n tail bs, unpack bs = Some (n :: tail) ->
  unpack (repeat Byte.xff k ++ bs) = Some ((k * 255 + n) :: tail).
Proof.
  induction k; intros n tail bs H; [exact H |].
  cbn [repeat app unpack]. rewrite (IHk _ _ _ H). reflexivity.
Qed.

Theorem unpack_pack : forall w, unpack (pack w) = Some w.
Proof.
  induction w as [|n w IH]; [reflexivity |].
  assert (B : unpack (low_byte n :: pack w) = Some ((n mod 255) :: w)).
  { cbn [unpack]. rewrite IH, low_byte_exact.
    assert (L : n mod 255 < 255) by (apply Nat.mod_upper_bound; discriminate).
    rewrite (proj2 (Nat.eqb_neq _ _) (Nat.lt_neq _ _ L)). reflexivity. }
  change (unpack (repeat Byte.xff (n / 255) ++ low_byte n :: pack w) = Some (n :: w)).
  rewrite (unpack_prefix _ _ _ _ B), Nat.mul_comm, <- Nat.div_mod by discriminate.
  reflexivity.
Qed.

Definition byte_dec (x y : byte) : {x = y} + {x <> y}.
Proof.
  destruct (Nat.eq_dec (Byte.to_nat x) (Byte.to_nat y)) as [H|H].
  - left. apply (f_equal Byte.of_nat) in H. now rewrite !Byte.of_to_nat in H; inversion H.
  - right. congruence.
Defined.

Definition parse_bytes (bs : list byte) : option (list nat) :=
  match unpack bs with
  | None => None
  | Some w => if list_eq_dec byte_dec bs (pack w) then Some w else None
  end.

Theorem byte_round_trip : forall w bs, parse_bytes bs = Some w <-> bs = pack w.
Proof.
  intros w bs. unfold parse_bytes. split.
  - destruct (unpack bs) as [ns|]; [|discriminate].
    destruct (list_eq_dec byte_dec bs (pack ns)); congruence.
  - intros ->. rewrite unpack_pack. destruct (list_eq_dec byte_dec _ _); congruence.
Qed.

Definition replay_bytes (a : formula) (bs : list byte) : bool :=
  match parse_bytes bs with
  | Some w => replay a w
  | None => false
  end.

Theorem replay_bytes_exact : forall a bs, replay_bytes a bs = true <->
  exists p, bs = pack (encode a p) /\ HasType [] p a.
Proof.
  intros a bs. unfold replay_bytes. split.
  - destruct (parse_bytes bs) as [w|] eqn:E; [|discriminate].
    apply byte_round_trip in E. rewrite replay_exact. intros [p [-> D]]. now exists p.
  - intros [p [E D]]. apply byte_round_trip in E. rewrite E, replay_exact. now exists p.
Qed.

Theorem replay_bytes_valid : forall a bs, replay_bytes a bs = true ->
  forall rho sigma, holds rho sigma a.
Proof.
  intros a bs H. apply replay_bytes_exact in H as [p [_ D]].
  apply (accepted_valid p). now rewrite optimization_exact, checker_exact.
Qed.

(* Independent closed certificates may finish in any order. Match each
   completion once against the reviewed slot, statement and exact bytes. *)
Record task := Task { slot : nat; goal : formula; evidence : list byte }.

Definition task_dec (x y : task) : {x = y} + {x <> y}.
Proof. decide equality; [apply list_eq_dec, byte_dec | apply formula_dec | apply Nat.eq_dec]. Defined.

Definition Verified (t : task) :=
  exists p, evidence t = pack (encode (goal t) p) /\ HasType [] p (goal t).

Fixpoint take_one (t : task) (pending : list task) : option (list task) :=
  match pending with
  | [] => None
  | x :: xs =>
      if task_dec t x then Some xs else option_map (cons x) (take_one t xs)
  end.

Lemma take_sound : forall t pending rest, take_one t pending = Some rest ->
  Permutation pending (t :: rest).
Proof.
  intros t pending. induction pending as [|x xs IH]; intros rest H; cbn in H; [discriminate |].
  destruct (task_dec t x) as [->|]; [inversion H; reflexivity |].
  destruct (take_one t xs) eqn:E; inversion H; subst.
  eapply Permutation_trans; [apply perm_skip, IH; reflexivity | apply perm_swap].
Qed.

Lemma take_complete : forall t pending, In t pending -> exists rest, take_one t pending = Some rest.
Proof.
  intros t pending. induction pending as [|x xs IH]; cbn; [contradiction |].
  destruct (task_dec t x); [intro; exists xs; reflexivity |]. intros [H|H]; [congruence |].
  destruct (IH H) as [rest ->]. exists (x :: rest). reflexivity.
Qed.

Fixpoint discharge (finished pending : list task) : option (list task) :=
  match finished with
  | [] => Some pending
  | t :: tail =>
      match take_one t pending with
      | None => None
      | Some rest =>
          if replay_bytes (goal t) (evidence t) then discharge tail rest else None
      end
  end.

Lemma discharge_sound : forall finished pending rest,
  discharge finished pending = Some rest ->
  Permutation pending (finished ++ rest) /\ Forall Verified finished.
Proof.
  induction finished as [|t tail IH]; intros pending rest H; cbn in *.
  - inversion H. split; [reflexivity | constructor].
  - destruct (take_one t pending) as [xs|] eqn:E; [|discriminate].
    destruct (replay_bytes _ _) eqn:V; [|discriminate].
    destruct (IH xs rest H) as [P F]. split.
    + eapply Permutation_trans; [exact (take_sound _ _ _ E) | now apply perm_skip].
    + constructor; [now apply replay_bytes_exact | exact F].
Qed.

Theorem pending_sound : forall finished pending rest,
  discharge finished pending = Some rest ->
  (Forall Verified pending <-> Forall Verified rest).
Proof.
  intros finished pending rest H. destruct (discharge_sound _ _ _ H) as [P F].
  split; intro R.
  - apply (Permutation_Forall P) in R. now apply Forall_app in R as [_ R].
  - symmetry in P. apply (Permutation_Forall P), Forall_app. auto.
Qed.

Lemma discharge_complete : forall finished pending,
  Permutation pending finished -> Forall Verified pending ->
  discharge finished pending = Some [].
Proof.
  induction finished as [|t tail IH]; intros pending P F.
  - symmetry in P. now apply Permutation_nil in P as ->.
  - assert (M : In t pending) by (eapply Permutation_in; [symmetry; exact P | now left]).
    destruct (take_complete _ _ M) as [xs E]. cbn. rewrite E.
    apply take_sound in E. apply (Permutation_Forall E) in F.
    inversion F as [|? ? V R]; subst.
    unfold Verified in V. apply replay_bytes_exact in V. rewrite V.
    apply IH; [|exact R]. apply Permutation_cons_inv with t.
    transitivity pending; [now symmetry | exact P].
Qed.

Definition batch (requested finished : list task) :=
  match discharge finished requested with Some [] => Some requested | _ => None end.

Theorem batch_exact : forall requested finished published,
  batch requested finished = Some published <->
  published = requested /\ Permutation requested finished /\ Forall Verified requested.
Proof.
  intros requested finished published. unfold batch. split.
  - destruct (discharge finished requested) as [[|t xs]|] eqn:E; try discriminate.
    inversion 1; subst. destruct (discharge_sound _ _ _ E) as [P F]. rewrite app_nil_r in P.
    split; [reflexivity |]. split; [exact P |]. symmetry in P. exact (Permutation_Forall P F).
  - intros [-> [P F]]. now rewrite (discharge_complete _ _ P F).
Qed.

Theorem batch_order_independent : forall requested xs ys, Permutation xs ys ->
  batch requested xs = batch requested ys.
Proof.
  assert (E : forall requested xs ys pub, Permutation xs ys ->
    batch requested xs = Some pub -> batch requested ys = Some pub).
  { intros requested xs ys pub P. rewrite !batch_exact.
    intros [-> [Q F]]. split; [reflexivity |]. split; [now transitivity xs | exact F]. }
  intros requested xs ys P.
  destruct (batch requested xs) as [pub|] eqn:X; [symmetry; now apply (E _ _ _ _ P) |].
  destruct (batch requested ys) as [pub|] eqn:Y; [|reflexivity].
  symmetry in P. now rewrite (E _ _ _ _ P Y) in X.
Qed.

Example batch_refusals :
  let a := Equal (Lit 0) (Lit 0) in
  let w := pack (encode a (Refl (Lit 0))) in
  let x := Task 0 a w in let y := Task 1 a w in
  let bad := Task 1 a (pack (encode a (Ref 0))) in
  batch [x; y] [y; x] = Some [x; y] /\
  batch [x; y] [x] = None /\ batch [x; y] [x; x] = None /\
  batch [x; y] [x; bad] = None /\ batch [x; bad] [bad; x] = None.
Proof. repeat split. Qed.

Example refuse_truncated_word : parse_bytes [Byte.xff] = None.
Proof. reflexivity. Qed.

Example compose_open_equalities :
  let h := Equal (Name 0) (Plus (Lit 8) (Lit 9)) in
  let k := Equal (Lit 17) (Name 1) in
  let goal := Arrow h (Arrow k (Equal (Name 0) (Name 1))) in
  replay goal (encode goal (Lam h (Lam k (Chain (Ref 1) (Ref 0))))) = true.
Proof. reflexivity. Qed.

Example apply_bound_congruence :
  let h := Equal (Name 0) (Name 1) in
  let goal := Arrow h (Equal (Plus (Name 1) (Lit 1)) (Plus (Name 0) (Lit 1))) in
  let p := Lam h (Bind (App (Lam h (Sym (Ref 0))) (Ref 0)) (AddCongr (Ref 0) (Refl (Lit 1)))) in
  replay goal (encode goal p) = true.
Proof. reflexivity. Qed.

Example refuse_bad_chain :
  let h := Equal (Name 0) (Lit 17) in
  let goal := Arrow h (Equal (Name 0) (Lit 18)) in
  replay goal (encode goal (Lam h (Chain (Ref 0) (Refl (Lit 18))))) = false.
Proof. reflexivity. Qed.

Example refuse_convertible_replacement :
  replay (Equal (Plus (Lit 8) (Lit 9)) (Lit 17))
    (encode (Equal (Lit 17) (Lit 17)) (Refl (Lit 17))) = false.
Proof. reflexivity. Qed.

Example refuse_bad_stream :
  replay Bot (encode Bot (Ref 0)) = false /\
  decode [3; 7] = None /\ decode [3; 7; 16; 3] = None /\ decode [3; 7; 3] = None.
Proof. repeat split. Qed.

(* Binding structure for the [checker](../toolchain/minicic_checker.py).
   Fork combines children and Scope records the number of variables bound
   over one child. A branch of a match may introduce several at once. *)
Module Fusion.

Inductive tree :=
| Leaf (tag : nat)
| Var (i : nat)
| Fork (a b : tree)
| Scope (arity : nat) (body : tree).

Fixpoint lift (n cutoff : nat) (t : tree) : tree :=
  match t with
  | Leaf _ => t
  | Var i => if i <? cutoff then t else Var (i + n)
  | Fork a b => Fork (lift n cutoff a) (lift n cutoff b)
  | Scope k b => Scope k (lift n (cutoff + k) b)
  end.

Fixpoint single (d : nat) (x t : tree) : tree :=
  match t with
  | Leaf _ => t
  | Var i => if i <? d then t else if i =? d then x else Var (i - 1)
  | Fork a b => Fork (single d x a) (single d x b)
  | Scope k b => Scope k (single (d + k) (lift k 0 x) b)
  end.

(* The list starts at the innermost binder. Ordinary evaluation first
   substitutes for the outermost binder, under all remaining binders. *)
Fixpoint sequential (d : nat) (args : list tree) (t : tree) : tree :=
  match args with
  | [] => t
  | x :: xs => single d (lift d 0 x) (sequential (S d) xs t)
  end.

Fixpoint fused (d : nat) (args : list tree) (t : tree) : tree :=
  match t with
  | Leaf _ => t
  | Var i =>
      if i <? d then t else
        match nth_error args (i - d) with
        | Some x => lift d 0 x
        | None => Var (i - length args)
        end
  | Fork a b => Fork (fused d args a) (fused d args b)
  | Scope k b => Scope k (fused (d + k) args b)
  end.

Lemma lift_add : forall t a b c, lift b c (lift a c t) = lift (a + b) c t.
Proof.
  induction t; intros; cbn [lift]; [reflexivity | | |].
  - destruct (i <? c) eqn:E; cbn [lift]; rewrite ?E; [reflexivity |].
    apply Nat.ltb_ge in E. rewrite (proj2 (Nat.ltb_ge (i + a) c) ltac:(lia)).
    now rewrite Nat.add_assoc.
  - now rewrite IHt1, IHt2.
  - now rewrite IHt.
Qed.

Lemma skip_lifted : forall t d c x,
  single (c + d) x (lift (S d) c t) = lift d c t.
Proof.
  induction t; intros; cbn [lift single]; [reflexivity | |now rewrite IHt1, IHt2 |].
  - destruct (i <? c) eqn:E; cbn [single].
    + apply Nat.ltb_lt in E. now rewrite (proj2 (Nat.ltb_lt i (c + d)) ltac:(lia)).
    + apply Nat.ltb_ge in E. rewrite (proj2 (Nat.ltb_ge (i + S d) (c + d)) ltac:(lia)).
      rewrite (proj2 (Nat.eqb_neq (i + S d) (c + d)) ltac:(lia)). f_equal. lia.
  - replace (c + d + arity) with (c + arity + d) by lia. now rewrite IHt.
Qed.

Lemma fuse_one : forall t d x xs,
  single d (lift d 0 x) (fused (S d) xs t) = fused d (x :: xs) t.
Proof.
  induction t; intros; cbn [fused single]; [reflexivity | |now rewrite IHt1, IHt2 |].
  - destruct (Nat.lt_trichotomy i d) as [L|[->|G]].
    + rewrite (proj2 (Nat.ltb_lt i (S d)) ltac:(lia)). cbn [single].
      now rewrite (proj2 (Nat.ltb_lt _ _) L).
    + rewrite Nat.ltb_irrefl, (proj2 (Nat.ltb_lt d (S d)) ltac:(lia)), Nat.sub_diag.
      cbn [single nth_error]. now rewrite Nat.ltb_irrefl, Nat.eqb_refl.
    + rewrite (proj2 (Nat.ltb_ge i (S d)) ltac:(lia)), (proj2 (Nat.ltb_ge i d) ltac:(lia)).
      replace (i - d) with (S (i - S d)) by lia. cbn [nth_error].
      destruct (nth_error xs (i - S d)) as [y|] eqn:E.
      * exact (skip_lifted y d 0 _).
      * apply nth_error_None in E. cbn [single length].
        rewrite (proj2 (Nat.ltb_ge (i - length xs) d) ltac:(lia)).
        rewrite (proj2 (Nat.eqb_neq (i - length xs) d) ltac:(lia)).
        f_equal. lia.
  - rewrite lift_add. now rewrite IHt.
Qed.

Theorem fusion_exact : forall args d t, fused d args t = sequential d args t.
Proof.
  induction args; intros d t; cbn [sequential].
  - revert d. induction t; intros; cbn [fused]; [reflexivity | |now rewrite IHt1, IHt2 |now rewrite IHt].
    destruct (i <? d); [reflexivity |]. destruct (i - d); cbn; now rewrite Nat.sub_0_r.
  - now rewrite <- IHargs, fuse_one.
Qed.

(* Contract the selected prefix left to right. Each step consumes one
   unit of fuel, even when the implementation walks the body only once. *)
Fixpoint contract fuel (args : list tree) body {struct args} :=
  match args with
  | [] => Some (body, fuel)
  | x :: xs =>
      match fuel with
      | 0 => None
      | S n => contract n xs (single (length xs) (lift (length xs) 0 x) body)
      end
  end.

Lemma outer_first : forall xs d body x,
  sequential d (xs ++ [x]) body =
  sequential d xs (single (d + length xs) (lift (d + length xs) 0 x) body).
Proof.
  induction xs; intros; cbn [sequential length app].
  - now rewrite Nat.add_0_r.
  - rewrite IHxs. now rewrite Nat.add_succ_r.
Qed.

Theorem contract_exact : forall args fuel body,
  contract fuel args body =
  if length args <=? fuel then Some (fused 0 (rev args) body, fuel - length args) else None.
Proof.
  induction args as [|x xs IH]; intros fuel body.
  - cbn [contract length rev]. rewrite fusion_exact, Nat.sub_0_r. now destruct fuel.
  - destruct fuel; [reflexivity |]. cbn [length contract rev Nat.leb Nat.sub].
    rewrite IH, !fusion_exact, outer_first, length_rev. reflexivity.
Qed.

(* Coarse machine words are outside this model. Names are interned in a
   common namespace. Each [MiniCIC constructor](../toolchain/minicic_checker.py)
   has a separate tag and keeps every binder and branch field. *)
Module Resident.

Inductive node :=
| Proposition
| Universe (level : nat)
| Local (i : nat)
| Constant (name : nat)
| Family (name : nat)
| Construct (name number : nat)
| Product (name : nat) (dom body : node)
| Lambda (name : nat) (dom body : node)
| Apply (fn arg : node)
| LetValue (name : nat) (v ty body : node)
| Inspect (name : nat) (scrut motive : node) (arms : branches) (returns : bool)
| Recursive (name arg : nat) (ty body : node)
with branches :=
| Done
| Arm (arity : nat) (body : node) (tail : branches).

Scheme node_recursion := Induction for node Sort Prop
  with branch_recursion := Induction for branches Sort Prop.
Combined Scheme syntax_induction from node_recursion, branch_recursion.

Fixpoint quote (t : node) : tree :=
  match t with
  | Proposition => Leaf 0
  | Universe l => Fork (Leaf 1) (Leaf l)
  | Local i => Var i
  | Constant n => Fork (Leaf 2) (Leaf n)
  | Family n => Fork (Leaf 3) (Leaf n)
  | Construct n i => Fork (Leaf 4) (Fork (Leaf n) (Leaf i))
  | Product n a b => Fork (Leaf 5) (Fork (Leaf n) (Fork (quote a) (Scope 1 (quote b))))
  | Lambda n a b => Fork (Leaf 6) (Fork (Leaf n) (Fork (quote a) (Scope 1 (quote b))))
  | Apply a b => Fork (Leaf 7) (Fork (quote a) (quote b))
  | LetValue n v a b =>
      Fork (Leaf 8) (Fork (Leaf n) (Fork (quote v) (Fork (quote a) (Scope 1 (quote b)))))
  | Inspect n scr mot arms ret =>
      Fork (Leaf 9) (Fork (Leaf n) (Fork (quote scr)
        (Fork (quote mot) (Fork (quote_arms arms) (Leaf (if ret then 1 else 0))))))
  | Recursive n i a b =>
      Fork (Leaf 10) (Fork (Leaf n) (Fork (Leaf i) (Fork (quote a) (Scope 1 (quote b)))))
  end
with quote_arms (bs : branches) : tree :=
  match bs with
  | Done => Leaf 0
  | Arm k b rest => Fork (Scope k (quote b)) (quote_arms rest)
  end.

Lemma syntax_injective :
  (forall x y, quote x = quote y -> x = y) /\
  (forall x y, quote_arms x = quote_arms y -> x = y).
Proof.
  apply syntax_induction; intros; match goal with
  | H : _ = quote ?y |- _ => destruct y
  | H : _ = quote_arms ?y |- _ => destruct y
  end; cbn in *; match goal with H : _ = _ |- _ => inversion H; subst end;
    f_equal; auto.
  destruct returns, returns0; congruence.
Qed.

Theorem quote_injective x y : quote x = quote y -> x = y.
Proof. apply (proj1 syntax_injective). Qed.

(* Each traversal encounters the value, type and body of a local in that
   order. Only the body lies under a binder. A branch opens all its fields
   at once. The motive term contains its own binders. *)
Fixpoint walk (at_var : nat -> nat -> node) (d : nat) (t : node) : node :=
  match t with
  | Local i => at_var d i
  | Product n a b => Product n (walk at_var d a) (walk at_var (d+1) b)
  | Lambda n a b => Lambda n (walk at_var d a) (walk at_var (d+1) b)
  | Apply a b => Apply (walk at_var d a) (walk at_var d b)
  | LetValue n v a b => LetValue n (walk at_var d v) (walk at_var d a) (walk at_var (d+1) b)
  | Inspect n scr mot arms ret =>
      Inspect n (walk at_var d scr) (walk at_var d mot) (walk_arms at_var d arms) ret
  | Recursive n i a b => Recursive n i (walk at_var d a) (walk at_var (d+1) b)
  | _ => t
  end
with walk_arms (at_var : nat -> nat -> node) (d : nat) (bs : branches) : branches :=
  match bs with
  | Done => Done
  | Arm k b rest => Arm k (walk at_var (d+k) b) (walk_arms at_var d rest)
  end.

Definition shift n cutoff :=
  walk (fun d i => if i <? d then Local i else Local (i+n)) cutoff.

Lemma shift_spec n :
  (forall t d, quote (shift n d t) = lift n d (quote t)) /\
  (forall b d, quote_arms (walk_arms
    (fun d i => if i <? d then Local i else Local (i+n)) d b) = lift n d (quote_arms b)).
Proof.
  unfold shift. apply syntax_induction; intros; cbn [walk walk_arms quote quote_arms lift]; try reflexivity;
    try (destruct (i <? d); reflexivity);
    repeat match goal with H : forall d : nat, _ |- _ => progress rewrite H end; reflexivity.
Qed.

Theorem quote_shift n d t : quote (shift n d t) = lift n d (quote t).
Proof. apply (proj1 (shift_spec n)). Qed.

Definition replace_var (x : node) d i :=
  if i <? d then Local i else if i =? d then shift d 0 x else Local (i-1).

Definition replace d x := walk (replace_var x) d.

Lemma replace_spec x :
  (forall t d, quote (replace d x t) = single d (lift d 0 (quote x)) (quote t)) /\
  (forall bs d, quote_arms (walk_arms (replace_var x) d bs) =
     single d (lift d 0 (quote x)) (quote_arms bs)).
Proof.
  unfold replace. apply syntax_induction; intros; cbn [walk walk_arms quote quote_arms single]; try reflexivity;
    rewrite ?lift_add; try (unfold replace_var; destruct (i <? d), (i =? d);
      cbn; auto using quote_shift);
    repeat match goal with H : forall d : nat, _ |- _ => progress rewrite H end; reflexivity.
Qed.

Theorem quote_replace d x t : quote (replace d x t) = single d (lift d 0 (quote x)) (quote t).
Proof. apply (proj1 (replace_spec x)). Qed.

(* The reference path consumes the actual lambda chain. Domains, which
   may depend on earlier arguments, are substituted as ordinary syntax. *)
Inductive Prefix : nat -> node -> node -> Prop :=
| Here body : Prefix 0 body body
| Next k n dom body core : Prefix k body core -> Prefix (S k) (Lambda n dom body) core.

Lemma shift_zero t : shift 0 0 t = t.
Proof.
  apply quote_injective. rewrite quote_shift.
  assert (L : forall v d, lift 0 d v = v).
  { induction v; intros; cbn [lift]; try reflexivity.
    - rewrite Nat.add_0_r. destruct (i <? d); reflexivity.
    - now rewrite IHv1, IHv2.
    - now rewrite IHv. }
  apply L.
Qed.

Lemma prefix_replace k fn body x :
  Prefix k fn body -> forall d, Prefix k (replace d x fn) (replace (d+k) x body).
Proof.
  induction 1; intro d.
  - rewrite Nat.add_0_r. constructor.
  - replace (d + S k) with (d+1+k) by lia. constructor. apply IHPrefix.
Qed.

Fixpoint ordinary fuel (args : list node) (fn : node) {struct args} : option (node * nat) :=
  match args with
  | [] => Some (fn, fuel)
  | x :: xs =>
      match fuel, fn with
      | S f, Lambda _ _ b => ordinary f xs (replace 0 x b)
      | _, _ => None
      end
  end.

Definition quote_result := option_map (fun p : node * nat => (quote (fst p), snd p)).

Theorem ordinary_exact args : forall fn body fuel,
  Prefix (length args) fn body ->
  quote_result (ordinary fuel args fn) = contract fuel (map quote args) (quote body).
Proof.
  induction args as [|x xs IH]; intros fn body fuel P; inversion P; subst.
  - reflexivity.
  - destruct fuel; [reflexivity|]. cbn [ordinary map contract]. rewrite length_map.
    rewrite (IH _ (replace (length xs) x body)); [now rewrite quote_replace|].
    match goal with H : Prefix _ _ _ |- _ => exact (prefix_replace _ _ _ x H 0) end.
Qed.

(* At most one shifted value per slot survives, and a zero-depth use
   neither reads nor replaces it. Scope changes invalidate a hit unless
   the exact lifting depth matches. Arguments are innermost first. *)
Definition latest := nat -> option (nat * node).
Definition empty : latest := fun _ => None.
Definition valid (args : list node) (cache : latest) :=
  forall slot d v, cache slot = Some (d, v) ->
    exists x, nth_error args slot = Some x /\ v = shift d 0 x.

Lemma empty_valid args : valid args empty.
Proof. intros slot d v H. discriminate. Qed.

Theorem slot_bound args cache :
  valid args cache -> forall slot d v, cache slot = Some (d,v) -> slot < length args.
Proof.
  intros V slot d v H. destruct (V _ _ _ H) as (x & E & _).
  apply nth_error_Some. rewrite E. discriminate.
Qed.

Definition remember_shift (cache : latest) slot d x : node * latest :=
  let v := shift d 0 x in
  (v, fun k => if k =? slot then Some (d,v) else cache k).

Lemma remember_valid args cache slot d x :
  valid args cache -> nth_error args slot = Some x ->
  valid args (snd (remember_shift cache slot d x)).
Proof.
  intros V E k h y H. cbn in H. destruct (k =? slot) eqn:A.
  - apply Nat.eqb_eq in A. subst k. inversion H. exists x. auto.
  - now apply V.
Qed.

Definition pick (args : list node) d i (cache : latest) : node * latest :=
  if i <? d then (Local i,cache) else
  let slot := i-d in
  match nth_error args slot with
  | None => (Local (i - length args), cache)
  | Some x =>
      if d =? 0 then (x,cache) else
      match cache slot with
      | Some (seen,v) =>
          if seen =? d then (v,cache) else remember_shift cache slot d x
      | None => remember_shift cache slot d x
      end
  end.

Lemma pick_exact args d i cache :
  valid args cache ->
  let '(v,next) := pick args d i cache in
    quote v = fused d (map quote args) (Var i) /\ valid args next.
Proof.
  intro V. unfold pick. cbn [fused]. destruct (i <? d); [auto|].
  rewrite nth_error_map, length_map. destruct (nth_error args (i-d)) as [x|] eqn:E; [|auto].
  cbn [option_map]. rewrite <- quote_shift.
  destruct (d =? 0) eqn:D.
  - apply Nat.eqb_eq in D. subst d. rewrite shift_zero. auto.
  - pose proof (remember_valid args cache (i-d) d x V E) as R.
    destruct (cache (i-d)) as [[seen v]|] eqn:F; [|split; [reflexivity|exact R]].
    destruct (seen =? d) eqn:A; [|split; [reflexivity|exact R]].
    apply Nat.eqb_eq in A. subst seen. destruct (V _ _ _ F) as (y & B & C).
    rewrite E in B. inversion B; subst. auto.
Qed.

Fixpoint instantiate (args : list node) (d : nat) (t : node) (cache : latest)
    : node * latest :=
  match t with
  | Local i => pick args d i cache
  | Product n a b =>
      let '(a',ca) := instantiate args d a cache in
      let '(b',cb) := instantiate args (d+1) b ca in (Product n a' b', cb)
  | Lambda n a b =>
      let '(a',ca) := instantiate args d a cache in
      let '(b',cb) := instantiate args (d+1) b ca in (Lambda n a' b', cb)
  | Apply a b =>
      let '(a',ca) := instantiate args d a cache in
      let '(b',cb) := instantiate args d b ca in (Apply a' b', cb)
  | LetValue n v a b =>
      let '(v',cv) := instantiate args d v cache in
      let '(a',ca) := instantiate args d a cv in
      let '(b',cb) := instantiate args (d+1) b ca in (LetValue n v' a' b', cb)
  | Inspect n scr mot arms ret =>
      let '(s',cs) := instantiate args d scr cache in
      let '(m',cm) := instantiate args d mot cs in
      let '(arms',ca) := instantiate_arms args d arms cm in (Inspect n s' m' arms' ret, ca)
  | Recursive n i a b =>
      let '(a',ca) := instantiate args d a cache in
      let '(b',cb) := instantiate args (d+1) b ca in (Recursive n i a' b', cb)
  | _ => (t,cache)
  end
with instantiate_arms (args : list node) (d : nat) (bs : branches) (cache : latest)
    : branches * latest :=
  match bs with
  | Done => (Done,cache)
  | Arm k b rest =>
      let '(b',cb) := instantiate args (d+k) b cache in
      let '(tail,ct) := instantiate_arms args d rest cb in (Arm k b' tail, ct)
  end.

Lemma cache_preserved args :
  (forall t d c, valid args c ->
    let '(u,next) := instantiate args d t c in
    quote u = fused d (map quote args) (quote t) /\ valid args next) /\
  (forall bs d c, valid args c ->
    let '(arms,next) := instantiate_arms args d bs c in
    quote_arms arms = fused d (map quote args) (quote_arms bs) /\ valid args next).
Proof.
  apply syntax_induction; intros;
    cbn [instantiate instantiate_arms]; try apply pick_exact; try assumption;
    repeat match goal with
    | IH : forall d c, valid args c -> _, V : valid args ?c |- context [instantiate args ?dep ?t ?c] =>
        match type of IH with context [instantiate args _ t _] =>
          specialize (IH dep c V); destruct (instantiate args dep t c); destruct IH
        end
    | IH : forall d c, valid args c -> _, V : valid args ?c |- context [instantiate_arms args ?dep ?t ?c] =>
        match type of IH with context [instantiate_arms args _ t _] =>
          specialize (IH dep c V); destruct (instantiate_arms args dep t c); destruct IH
        end
    end; cbn [quote quote_arms fused]; (split; [congruence|assumption]).
Qed.

Theorem instantiate_exact args d t c :
  valid args c -> let '(v,next) := instantiate args d t c in
  quote v = sequential d (map quote args) (quote t) /\ valid args next.
Proof. rewrite <- fusion_exact. apply (proj1 (cache_preserved args)). Qed.

Definition optimize (fuel : nat) (args : list node) (body : node) :=
  if length args <=? fuel
  then Some (fst (instantiate (rev args) 0 body empty), fuel - length args)
  else None.

Lemma result_injective x y : quote_result x = quote_result y -> x = y.
Proof.
  destruct x as [[v d]|], y as [[w e]|]; cbn; try discriminate; [|reflexivity].
  inversion 1. f_equal. f_equal. apply quote_injective. assumption.
Qed.

Theorem optimize_exact args fn body fuel :
  Prefix (length args) fn body ->
  optimize fuel args body = ordinary fuel args fn.
Proof.
  intro P. apply result_injective. rewrite (ordinary_exact args _ _ _ P), contract_exact, length_map.
  unfold optimize. destruct (length args <=? fuel); [|reflexivity].
  pose proof (proj1 (cache_preserved (rev args)) body 0 empty (empty_valid _)) as H.
  destruct (instantiate (rev args) 0 body empty) as [v c]. destruct H as [E _].
  unfold quote_result. cbn. rewrite E, map_rev. reflexivity.
Qed.


(* Select a maximal syntactic lambda prefix. An extra actual argument
   must survive when the substituted body itself becomes a function. *)
Fixpoint select (args : list node) fuel fn {struct args} : list node * node * list node :=
  match args, fuel, fn with
  | x :: xs, S n, Lambda _ _ b =>
      let '(used,body,rest) := select xs n b in (x :: used,body,rest)
  | _, _, _ => ([],fn,args)
  end.

Lemma select_exact args : forall fuel fn,
  let '(used,body,rest) := select args fuel fn in
  args = used ++ rest /\ Prefix (length used) fn body /\ length used <= fuel /\
  (rest = [] \/ length used = fuel \/ forall n a b, body <> Lambda n a b).
Proof.
  induction args as [|x xs IH]; intros fuel fn.
  - cbn [select]. repeat split; auto using Here, Nat.le_0_l.
  - destruct fuel; [cbn; repeat split; auto using Here|].
    destruct fn as [|l|i|n|n|n i|n a b|n a b|a b|n v a b|n u m bs r|n i a b];
      cbn [select]; try solve [
      split; [reflexivity|]; split; [constructor|]; split; [apply Nat.le_0_l|];
        right; right; discriminate ].
    specialize (IH fuel b).
    destruct (select xs fuel b) as [[used core] rest].
    destruct IH as (A & B & C & D). cbn [length app]. split; [congruence|].
    split; [now constructor|]. split; [lia|]. destruct D as [D|[D|D]]; auto.
Qed.

(* Count beta steps alone. Head lookup, reassembly and other reductions
   in the full checker have separate costs. *)
Fixpoint serial (fuel : nat) (fn : node) (args : list node) {struct fuel}
    : option (node * list node * nat) :=
  match fn,args with
  | Lambda _ _ b, x :: xs =>
      match fuel with
      | 0 => None
      | S n => serial n (replace 0 x b) xs
      end
  | _,_ => Some (fn,args,fuel)
  end.

Definition resume (result : option (node * nat)) (rest : list node) :=
  match result with
  | None => None
  | Some (v,n) => serial n v rest
  end.

Lemma serial_prefix args : forall fn body fuel rest,
  Prefix (length args) fn body ->
  resume (ordinary fuel args fn) rest = serial fuel fn (args ++ rest).
Proof.
  induction args as [|x xs IH]; intros fn body fuel rest P; inversion P; subst.
  - reflexivity.
  - destruct fuel; [reflexivity|]. cbn [serial app ordinary].
    eapply IH. match goal with H : Prefix _ _ _ |- _ => exact (prefix_replace _ _ _ x H 0) end.
Qed.

Definition dispatch fuel fn args :=
  let '(used,body,rest) := select args fuel fn in
  (fst (instantiate (rev used) 0 body empty),rest,fuel - length used).

Theorem dispatch_exact fuel fn args :
  let '(v,rest,n) := dispatch fuel fn args in
  serial n v rest = serial fuel fn args.
Proof.
  unfold dispatch. pose proof (select_exact args fuel fn) as H.
  destruct (select args fuel fn) as [[used b] rest].
  destruct H as (A & P & B & _).
  rewrite A, <- (serial_prefix _ _ _ _ _ P), <- (optimize_exact _ _ _ _ P).
  unfold optimize. rewrite (proj2 (Nat.leb_le _ _) B). reflexivity.
Qed.

Lemma dispatch_progress fuel n d b x xs :
  let '(_,_,remaining) := dispatch (S fuel) (Lambda n d b) (x :: xs) in remaining <= fuel.
Proof.
  unfold dispatch. cbn [select]. destruct (select xs fuel b) as [[used u] rest].
  cbn [length Nat.sub]. apply Nat.le_sub_l.
Qed.

Fixpoint blocks (rounds fuel : nat) (fn : node) (args : list node) {struct rounds}
    : option (node * list node * nat) :=
  match fn, args with
  | Lambda _ _ _, _ :: _ =>
      match rounds, fuel with
      | S k, S _ =>
          let '(v,rest,n) := dispatch fuel fn args in blocks k n v rest
      | _, _ => None
      end
  | _,_ => Some (fn,args,fuel)
  end.

Theorem blocks_exact rounds : forall fuel fn args, fuel <= rounds ->
  blocks rounds fuel fn args = serial fuel fn args.
Proof.
  induction rounds as [|rounds IH]; intros fuel fn args bound.
  - assert (fuel = 0) by lia. subst. destruct fn, args; reflexivity.
  - destruct fuel, fn, args; try reflexivity.
    pose proof (dispatch_exact (S fuel) (Lambda name fn1 fn2) (n :: args)) as E.
    pose proof (dispatch_progress fuel name fn1 fn2 n args) as L.
    cbn [blocks]. destruct (dispatch (S fuel) (Lambda name fn1 fn2) (n :: args))
      as [[v rest] k]. rewrite IH; [exact E|lia].
Qed.

Example changing_depth :
  let args := [Local 2] in
  let body := Apply (Lambda 1 Proposition (Local 1))
                    (Inspect 3 (Local 0) Proposition (Arm 2 (Local 2) Done) true) in
  let '(out,c) := instantiate args 0 body empty in
  out = Apply (Lambda 1 Proposition (Local 3))
              (Inspect 3 (Local 2) Proposition (Arm 2 (Local 4) Done) true) /\
  c 0 = Some (2, Local 4) /\ c 1 = None.
Proof. repeat split. Qed.

Example stale_depth :
  pick [Local 2] 2 2 (fun _ => Some (1, Local 3)) =
    remember_shift (fun _ => Some (1, Local 3)) 0 2 (Local 2) /\
  ~ valid [Local 2] (fun i => if i =? 0 then Some (2, Local 3) else None).
Proof.
  split; [reflexivity|]. intro H.
  destruct (H 0 2 (Local 3) eq_refl) as (x & E & F). inversion E. subst. discriminate.
Qed.

Example over_application :
  let id := Lambda 1 Proposition (Local 0) in
  let f := Lambda 1 Proposition (Lambda 2 Proposition (Local 1)) in
  let args := [id; Local 2; Local 7] in
  dispatch 2 f args = (id,[Local 7],0) /\
  blocks 2 2 f args = None /\ blocks 3 3 f args = Some (Local 7,[],0).
Proof. repeat split. Qed.


End Resident.

End Fusion.

(* Products over natural indices. A caller supplies an index and a MiniCore
   proof of the domain predicate at that index. Rocq functions bind the
   index in the result and both arguments in the body. This extension is
   independent of the certificate encoding and of the normalizer. *)
Module Dependent.

Lemma conv_refl : forall a, Conv a a.
Proof. induction a; constructor; auto using EId. Qed.

Lemma conv_sym : forall a b, Conv a b -> Conv b a.
Proof. induction 1; constructor; auto using ERev. Qed.

Lemma conv_trans : forall a b c, Conv a b -> Conv b c -> Conv a c.
Proof.
  intros a b c H. revert c. induction H; intros c K; inversion K; subst;
    constructor; eauto using EChain.
Qed.

Lemma transport : forall g p a b, HasType g p a -> Conv a b -> HasType g p b.
Proof.
  intros g p a b [c [H E]] F. exists c. split; [exact H | eapply conv_trans; eauto].
Qed.

Inductive ty :=
| Sort
| Claim (a : formula)
| Pi (dom : index -> formula) (cod : index -> ty)
| LetTy (i : index) (body : index -> ty).

Inductive Converts : ty -> ty -> Prop :=
| Id : forall a, Converts a a
| Trans : forall a b c, Converts a b -> Converts b c -> Converts a c
| UnderClaim : forall a b, Conv a b -> Converts (Claim a) (Claim b)
| UnderPi : forall a b c d, (forall i, Conv (a i) (c i)) ->
    (forall i, Converts (b i) (d i)) -> Converts (Pi a b) (Pi c d)
| UnfoldLet : forall i b, Converts (LetTy i b) (b i)
| FoldLet : forall i b, Converts (b i) (LetTy i b).

Lemma symmetric : forall x y, Converts x y -> Converts y x.
Proof.
  induction 1; eauto using Id, Trans, UnderClaim, UnderPi, conv_sym, FoldLet, UnfoldLet.
Qed.

(* Expose a product through local bindings. In particular, the intermediate
   type in a transitive conversion need not be a syntactic product. *)
Inductive Exposes : ty -> (index -> formula) -> (index -> ty) -> Prop :=
| Direct : forall a b, Exposes (Pi a b) a b
| UnderLet : forall i body a b, Exposes (body i) a b -> Exposes (LetTy i body) a b.

Lemma expose_conversion : forall x y, Converts x y ->
  forall a b, Exposes x a b ->
  exists c d, Exposes y c d /\ (forall i, Conv (a i) (c i)) /\ (forall i, Converts (b i) (d i)).
Proof.
  intros x y H. induction H; intros u v P.
  - exists u, v. auto using conv_refl, Id.
  - destruct (IHConverts1 _ _ P) as [m [n [Q [A B]]]].
    destruct (IHConverts2 _ _ Q) as [r [s [R [C D]]]].
    exists r, s. split; [exact R |]. split; intro i; eauto using conv_trans, Trans.
  - inversion P.
  - inversion P; subst. exists c, d. auto using Direct.
  - inversion P; subst. exists u, v. auto using conv_refl, Id.
  - exists u, v. eauto using UnderLet, conv_refl, Id.
Qed.

Theorem product_inversion : forall a b c d, Converts (Pi a b) (Pi c d) ->
  (forall i, Conv (a i) (c i)) /\ (forall i, Converts (b i) (d i)).
Proof.
  intros a b c d E. destruct (expose_conversion _ _ E _ _ (Direct a b)) as [u [v [P R]]].
  now inversion P; subst.
Qed.

Theorem product_not_sort : forall a b, ~ Converts (Pi a b) Sort.
Proof.
  intros a b E. destruct (expose_conversion _ _ E _ _ (Direct a b)) as [u [v [P _]]].
  inversion P.
Qed.

Inductive expr :=
| Quote (a : formula)
| Provide (p : term)
| Abstract (body : index -> term -> expr)
| Call (f : expr) (i : index) (p : term)
| LocalIndex (i : index) (body : index -> expr).

Inductive Typed (g : list formula) : expr -> ty -> Prop :=
| TQuote : forall a, Typed g (Quote a) Sort
| TProof : forall p a, HasType g p a -> Typed g (Provide p) (Claim a)
| TAbstract : forall a b body,
    (forall i p, HasType g p (a i) -> Typed g (body i p) (b i)) ->
    Typed g (Abstract body) (Pi a b)
| TCall : forall f a b i p, Typed g f (Pi a b) -> HasType g p (a i) ->
    Typed g (Call f i p) (b i)
| TLocal : forall i body b, Typed g (body i) (b i) -> Typed g (LocalIndex i body) (LetTy i b)
| TConvert : forall e x y, Typed g e x -> Converts x y -> Typed g e y.

Inductive WeakHead : expr -> expr -> Prop :=
| Beta : forall body i p, WeakHead (Call (Abstract body) i p) (body i p)
| FunctionStep : forall f f' i p, WeakHead f f' -> WeakHead (Call f i p) (Call f' i p)
| LocalStep : forall i body, WeakHead (LocalIndex i body) (body i).

Lemma abstract_inversion : forall g body t, Typed g (Abstract body) t ->
  exists a b, (forall i p, HasType g p (a i) -> Typed g (body i p) (b i)) /\
    Converts (Pi a b) t.
Proof.
  intros g body t H. remember (Abstract body) as e. induction H; inversion Heqe; subst.
  - exists a, b. auto using Id.
  - destruct (IHTyped eq_refl) as [a [b [D C]]]. exists a, b. eauto using Trans.
Qed.

Theorem beta_preservation : forall g body a b i p,
  Typed g (Abstract body) (Pi a b) -> HasType g p (a i) -> Typed g (body i p) (b i).
Proof.
  intros g body a b i p H P. destruct (abstract_inversion _ _ _ H) as [c [d [D E]]].
  destruct (product_inversion _ _ _ _ E) as [A B].
  eapply TConvert; [apply D | apply B]. eapply transport; [exact P | now apply conv_sym].
Qed.

Theorem weak_head_preservation : forall g e t, Typed g e t ->
  forall next, WeakHead e next -> Typed g next t.
Proof.
  intros g e t H. induction H; intros next S.
  - inversion S.
  - inversion S.
  - inversion S.
  - inversion S; subst; eauto using beta_preservation, TCall.
  - inversion S; subst. eauto using TConvert, FoldLet.
  - eauto using TConvert.
Qed.

(* Change the domain through a literal sum and a type abbreviation. The
   result after beta still contains the actual index supplied by the caller. *)
Example converted_beta :
  let a := fun i => Equal i (Plus (Lit 1) (Lit 2)) in
  let b := fun i => Equal i (Lit 3) in
  let body := fun (_ : index) p => Provide p in
  let result := fun i => Claim (a i) in
  Typed [] (Abstract body) (Pi b result) /\
  Typed [] (body (Lit 3) (Refl (Lit 3))) (result (Lit 3)).
Proof.
  intros a b body result.
  assert (F : Typed [] (Abstract body) (Pi b result)).
  { eapply TConvert with (x := Pi a result).
    - apply TAbstract. intros i p H. now apply TProof.
    - eapply Trans with (b := LetTy (Lit 0) (fun _ => Pi b result)).
      + eapply Trans; [|apply FoldLet]. apply UnderPi; [|intro; apply Id].
        intro i. constructor; [apply EId | apply EFold].
      + apply UnfoldLet. }
  split; [exact F |]. eapply beta_preservation; [exact F |].
  apply checker_exact. reflexivity.
Qed.

Fixpoint head_step (e : expr) : option expr :=
  match e with
  | LocalIndex i body => Some (body i)
  | Call f i p =>
      match head_step f with
      | Some f' => Some (Call f' i p)
      | None => match f with Abstract body => Some (body i p) | _ => None end
      end
  | _ => None
  end.

Lemma head_step_exact : forall e u, head_step e = Some u <-> WeakHead e u.
Proof.
  split.
  - revert u. induction e; intros u EStep; cbn [head_step] in EStep; try discriminate.
    + destruct (head_step e) eqn:E.
      * inversion EStep; subst. apply FunctionStep, IHe. reflexivity.
      * destruct e; inversion EStep; subst. apply Beta.
    + inversion EStep; subst. apply LocalStep.
  - induction 1; cbn [head_step]; [reflexivity | now rewrite IHWeakHead | reflexivity].
Qed.

Inductive NormalWithin : nat -> expr -> expr -> Prop :=
| Stop : forall n e, (forall u, ~ WeakHead e u) -> NormalWithin n e e
| More : forall n e u v, WeakHead e u -> NormalWithin n u v -> NormalWithin (S n) e v.

(* A unit of fuel pays for a contraction. Checking that the head is already
   irreducible consumes no fuel. Only exhaustion returns None. *)
Fixpoint whnf (fuel : nat) (e : expr) : option expr :=
  match head_step e with
  | None => Some e
  | Some u => match fuel with 0 => None | S k => whnf k u end
  end.

Theorem whnf_exact : forall n e v, whnf n e = Some v <-> NormalWithin n e v.
Proof.
  assert (N : forall e, head_step e = None <-> (forall u, ~ WeakHead e u)).
  { intro e. split.
    - intros H u W. apply head_step_exact in W. congruence.
    - intro H. destruct (head_step e) eqn:E; [|reflexivity].
      exfalso. eapply H, head_step_exact. exact E. }
  intros n e v. split.
  - revert e. induction n; intros e H; cbn [whnf] in H; destruct (head_step e) eqn:E;
      try discriminate; try (inversion H; subst; apply Stop, N; exact E).
    eapply More; [apply head_step_exact; exact E | now apply IHn].
  - induction 1.
    + apply N in H. destruct n; cbn [whnf]; now rewrite H.
    + apply head_step_exact in H. cbn [whnf]. now rewrite H.
Qed.

(* Accumulate arguments while descending the function of a call. A beta
   or local step then enters a structurally smaller body. *)
Fixpoint apply_args (e : expr) (args : list (index * term)) : expr :=
  match args with
  | [] => e
  | (i, p) :: tail => apply_args (Call e i p) tail
  end.

Lemma apply_step : forall args e u, WeakHead e u ->
  WeakHead (apply_args e args) (apply_args u args).
Proof.
  induction args as [|[i p] args IH]; intros e u S; cbn; [exact S | now apply IH, FunctionStep].
Qed.

Lemma apply_stuck : forall args e, head_step e = None -> (forall body, e <> Abstract body) ->
  head_step (apply_args e args) = None.
Proof.
  induction args as [|[i p] args IH]; intros e S N; cbn [apply_args]; [exact S |].
  apply IH; [|discriminate]. cbn [head_step]. rewrite S. destruct e; try reflexivity.
  exfalso. eapply N. reflexivity.
Qed.

Theorem whnf_total : forall e, exists n v, whnf n e = Some v.
Proof.
  assert (halt : forall e, head_step e = None -> exists n v, NormalWithin n e v).
  { intros e S. exists 0, e. apply Stop. intros v W. apply head_step_exact in W. congruence. }
  assert (total : forall e args, exists n v, NormalWithin n (apply_args e args) v).
  { induction e as [a|p|body IH|f IH i p|i body IH]; intro args.
    - apply halt, apply_stuck; [reflexivity | discriminate].
    - apply halt, apply_stuck; [reflexivity | discriminate].
    - destruct args as [|[i p] tail]; [apply halt; reflexivity |].
      destruct (IH i p tail) as [n [v H]]. exists (S n), v. cbn [apply_args].
      eapply More; [apply apply_step, Beta | exact H].
    - exact (IH ((i, p) :: args)).
    - destruct (IH i args) as [n [v H]]. exists (S n), v.
      eapply More; [apply apply_step, LocalStep | exact H]. }
  intro e. destruct (total e []) as [n [v H]]. exists n, v. now apply whnf_exact.
Qed.

Theorem whnf_more_fuel : forall n e v, whnf n e = Some v ->
  forall m, n <= m -> whnf m e = Some v.
Proof.
  intros n e v H. apply whnf_exact in H. induction H; intros m L; apply whnf_exact.
  - now apply Stop.
  - destruct m; [inversion L |]. eapply More; [exact H |].
    now apply whnf_exact, IHNormalWithin, Nat.succ_le_mono.
Qed.

(* The environment fixes the expression at each revision and slot. A hit
   at one budget cannot discharge a request at a different budget. *)
Record request := Request { revision : nat; position : nat; budget : nat }.
Definition request_dec (x y : request) : {x = y} + {x <> y}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Definition source (env : nat -> nat -> expr) (q : request) := env (revision q) (position q).
Definition HeadCache env c :=
  forall q v, In (q, v) c -> NormalWithin (budget q) (source env q) v.

Theorem bounded_whnf_exact : forall env cap c spent qs,
  HeadCache env c -> length c <= cap ->
  let run := fun q => whnf (budget q) (source env q) in
  bounded_trace request_dec run cap c spent qs = map run qs.
Proof.
  intros env cap c spent qs C B. apply bounded_trace_exact. split; [exact B |].
  intros q v H. now apply whnf_exact, C.
Qed.

Definition cached_whnf env (c : list (request * expr)) q :=
  match lookup request_dec c q with
  | Some v => (Some v, c)
  | None =>
      match whnf (budget q) (source env q) with
      | Some v => (Some v, (q, v) :: c)
      | None => (None, c)
      end
  end.

Theorem cached_whnf_exact : forall env c q, HeadCache env c ->
  let '(answer, next) := cached_whnf env c q in
  answer = whnf (budget q) (source env q) /\ HeadCache env next /\ incl c next /\
    match answer with Some v => lookup request_dec next q = Some v | None => next = c end.
Proof.
  intros env c q C. unfold cached_whnf. destruct (lookup request_dec c q) as [v|] eqn:E.
  - split; [symmetry; apply whnf_exact, C; now apply lookup_in in E |]. auto using incl_refl.
  - destruct (whnf _ _) as [v|] eqn:H; [|auto using incl_refl].
    split; [reflexivity |]. split.
    + intros r u [P|P]; [inversion P; subst; now apply whnf_exact | now apply C].
    + split; [apply incl_tl, incl_refl |]. cbn. destruct (request_dec q q); congruence.
Qed.

Theorem cached_whnf_preserves_type : forall env c q g t v,
  HeadCache env c -> Typed g (source env q) t ->
  fst (cached_whnf env c q) = Some v -> Typed g v t.
Proof.
  assert (N : forall n e v, NormalWithin n e v -> forall g t, Typed g e t -> Typed g v t).
  { induction 1; eauto using weak_head_preservation. }
  intros env c q g t v C T H. pose proof (cached_whnf_exact env c q C) as E.
  destruct (cached_whnf env c q) as [answer next]. cbn in H. rewrite (proj1 E) in H.
  apply whnf_exact in H. eapply N; eauto.
Qed.

Example refuse_stale_whnf :
  let env := fun rev pos => LocalIndex (Name pos) (fun i => Provide (Refl (Plus (Lit rev) i))) in
  let good := Request 0 2 1 in
  let c := snd (cached_whnf env [] good) in
  cached_whnf env c good = (Some (Provide (Refl (Plus (Lit 0) (Name 2)))), c) /\
  cached_whnf env c (Request 0 2 0) = (None, c) /\
  fst (cached_whnf env c (Request 1 2 1)) = Some (Provide (Refl (Plus (Lit 1) (Name 2)))) /\
  fst (cached_whnf env c (Request 0 3 1)) = Some (Provide (Refl (Plus (Lit 0) (Name 3)))).
Proof. repeat split. Qed.

End Dependent.

(* [Ordered worker ranges](../../docs/extensions/proof-automation-kernel-diversity.md#ordered-worker-results).
   A fixed checked prefix supplies the same deterministic per-body judgment
   to each worker. The trace retains the complete per-body work vectors,
   so accounting need not assume an additive measure for peaks. *)
Module Ordered.

Inductive reason :=
| Denied (diagnostic : nat)
| Unsupported (diagnostic : nat)
| Exhausted (diagnostic : nat).

Record result := Result { work : list nat; error : option reason }.
Definition row := (task * result)%type.
Definition packet := (nat * list row)%type.

Inductive trace :=
| Complete
| Missing
| Charged (job : task) (cost : list nat) (rest : trace)
| Failed (job : task) (cost : list nat) (why : reason).

Fixpoint join (a b : trace) :=
  match a with
  | Complete => b
  | Charged t cost tail => Charged t cost (join tail b)
  | _ => a
  end.

Fixpoint publish (history : trace) : option (list task) :=
  match history with
  | Complete => Some []
  | Charged t _ rest => option_map (cons t) (publish rest)
  | _ => None
  end.

Fixpoint serial (run : task -> result) (jobs : list task) : trace :=
  match jobs with
  | [] => Complete
  | t :: ts =>
      match run t with
      | Result cost None => Charged t cost (serial run ts)
      | Result cost (Some r) => Failed t cost r
      end
  end.

Fixpoint worker (run : task -> result) (jobs : list task) : list row :=
  match jobs with
  | [] => []
  | t :: ts =>
      let answer := run t in
      (t,answer) :: match error answer with Some _ => [] | None => worker run ts end
  end.

Fixpoint consume (jobs : list task) (rows : list row) : trace :=
  match jobs, rows with
  | [], [] => Complete
  | t :: ts, (u,answer) :: tail =>
      if task_dec t u then
        match answer with
        | Result cost None => Charged t cost (consume ts tail)
        | Result cost (Some r) => Failed t cost r
        end
      else Missing
  | _, _ => Missing
  end.

Fixpoint settle (generation : nat) (ranges : list (list task)) (answers : list packet) :=
  match ranges, answers with
  | [], [] => Complete
  | jobs :: xs, (token,rows) :: ys =>
      if token =? generation
      then join (consume jobs rows) (settle generation xs ys)
      else Missing
  | _, _ => Missing
  end.

Definition bundle generation run jobs : packet := (generation,worker run jobs).

Lemma consume_worker run jobs : consume jobs (worker run jobs) = serial run jobs.
Proof.
  induction jobs as [|t ts IH]; [reflexivity|]. cbn [worker consume serial].
  destruct (task_dec t t); [|contradiction].
  destruct (run t) as [cost [r|]]; cbn; congruence.
Qed.

Lemma serial_app run xs ys : serial run (xs ++ ys) = join (serial run xs) (serial run ys).
Proof.
  induction xs as [|t ts IH]; [reflexivity|]. cbn [app serial].
  destruct (run t) as [cost [r|]]; cbn; congruence.
Qed.

Theorem ranges_exact generation run ranges :
  settle generation ranges (map (bundle generation run) ranges) =
  serial run (concat ranges).
Proof.
  induction ranges as [|jobs xs IH]; [reflexivity|].
  cbn [map bundle settle concat]. rewrite Nat.eqb_refl, consume_worker, IH, serial_app. reflexivity.
Qed.

(* A worker may finish a later range first. The pool delivers each range
   under its original ticket. Missing tickets cannot supply an empty success. *)
Definition delivered gen run (jobs : nat -> list task) tickets :=
  map (fun i => (i, bundle gen run (jobs i))) tickets.

Definition fetch gen (finished : list (nat * packet)) (i : nat) : packet :=
  match find (fun entry => fst entry =? i) finished with
  | Some (_,answer) => answer
  | None => (S gen, [])
  end.

Lemma fetch_exact gen run jobs tickets i :
  In i tickets -> fetch gen (delivered gen run jobs tickets) i = bundle gen run (jobs i).
Proof.
  induction tickets as [|k ks IH]; [contradiction|]. intros [H|H].
  - subst. unfold fetch, delivered. cbn [map find fst]. now rewrite Nat.eqb_refl.
  - unfold fetch, delivered. cbn [map find fst]. destruct (k =? i) eqn:E.
    + apply Nat.eqb_eq in E. now subst.
    + exact (IH H).
Qed.

Theorem completion_order gen run jobs requested finished :
  Permutation requested finished ->
  settle gen (map jobs requested)
    (map (fetch gen (delivered gen run jobs finished)) requested) =
  serial run (concat (map jobs requested)).
Proof.
  intro P. rewrite <- (ranges_exact gen run (map jobs requested)).
  rewrite map_map. f_equal. apply map_ext_in. intros i H.
  apply fetch_exact. eapply Permutation_in; eauto.
Qed.

Definition ok (run : task -> result) (t : task) := error (run t) = None.

Theorem first_failure run prefix t tail cost why :
  Forall (ok run) prefix -> run t = Result cost (Some why) ->
  serial run (prefix ++ t :: tail) =
    fold_right (fun u next => Charged u (work (run u)) next) (Failed t cost why) prefix.
Proof.
  intro H. induction H; intro E; cbn [app serial fold_right].
  - now rewrite E.
  - unfold ok in H. destruct (run x) as [w [r|]]; [discriminate|]. cbn. now rewrite IHForall.
Qed.

Lemma serial_publishes run jobs :
  publish (serial run jobs) = Some jobs <-> Forall (ok run) jobs.
Proof.
  induction jobs as [|t ts IH]; [split; constructor|].
  rewrite Forall_cons_iff, <- IH. cbn [serial]. unfold ok.
  destruct (run t) as [cost [r|]]; cbn.
  - split; [discriminate|intros [H _]; discriminate].
  - destruct (publish (serial run ts)); cbn; split; intuition congruence.
Qed.

(* The sequence of worker declarations must match exactly, even when a
   submitted proof is valid for some other statement. *)
Definition matches (t : task) (entry : row) :=
  t = fst entry /\ error (snd entry) = None.

Definition aligned gen (jobs : list task) (answer : packet) :=
  fst answer = gen /\ Forall2 matches jobs (snd answer).

Lemma consume_complete jobs rows : forall published,
  publish (consume jobs rows) = Some published <->
  published = jobs /\ Forall2 matches jobs rows.
Proof.
  revert rows. induction jobs as [|t ts IH]; intros [|[u [w err]] rest] pub.
  - split; [inversion 1; subst; auto using Forall2_nil|intros [-> _]; reflexivity].
  - split; [discriminate|intros [_ H]; inversion H].
  - split; [discriminate|intros [_ H]; inversion H].
  - cbn [consume]. split.
    + destruct (task_dec t u) as [->|]; [|discriminate]. destruct err; [discriminate|].
      cbn [publish]. destruct (publish (consume ts rest)) as [tail|] eqn:E; [|discriminate].
      intro A. apply IH in E as [-> H]. inversion A. split; [reflexivity|].
      constructor; [split; reflexivity|exact H].
    + intros [-> H]. inversion H as [|? ? ? ? [E A] B]. cbn in E,A. subst.
      destruct (task_dec u u); [|contradiction]. cbn [publish].
      rewrite (proj2 (IH rest ts) (conj eq_refl B)). reflexivity.
Qed.

Lemma publish_join a b :
  publish (join a b) =
  match publish a, publish b with Some x, Some y => Some (x ++ y) | _,_ => None end.
Proof.
  induction a; cbn [join publish].
  - now destruct (publish b).
  - reflexivity.
  - rewrite IHa. destruct (publish a), (publish b); reflexivity.
  - reflexivity.
Qed.

Theorem publication_exact gen ranges replies : forall out,
  publish (settle gen ranges replies) = Some out <->
  out = concat ranges /\ Forall2 (aligned gen) ranges replies.
Proof.
  revert replies. induction ranges as [|jobs ranges IH]; intros [|[id rows] replies] out.
  - split; [inversion 1; subst; auto using Forall2_nil|intros [-> _]; reflexivity].
  - split; [discriminate|intros [_ H]; inversion H].
  - split; [discriminate|intros [_ H]; inversion H].
  - cbn [settle concat]. split.
    + destruct (id =? gen) eqn:E; [|discriminate]. apply Nat.eqb_eq in E.
      rewrite publish_join.
      destruct (publish (consume jobs rows)) as [xs|] eqn:A; [|discriminate].
      destruct (publish (settle gen ranges replies)) as [ys|] eqn:B; [|discriminate].
      intro C. apply consume_complete in A as [-> R]. apply IH in B as [-> T].
      inversion C. split; [reflexivity|]. constructor; [split; assumption|exact T].
    + intros [-> H]. inversion H as [|? ? ? ? [A B] C]. cbn in A,B. subst.
      rewrite Nat.eqb_refl, publish_join, (proj2 (consume_complete jobs rows jobs) (conj eq_refl B)),
        (proj2 (IH replies _) (conj eq_refl C)). reflexivity.
Qed.

Definition verify (t : task) :=
  Result [length (evidence t)]
    (if replay_bytes (goal t) (evidence t) then None else Some (Denied (slot t))).

Theorem certificate_publication gen jobs requested finished :
  Permutation requested finished ->
  let ranges := map jobs requested in
  let replies := map (fetch gen (delivered gen verify jobs finished)) requested in
  publish (settle gen ranges replies) = Some (concat ranges) <->
    Forall Verified (concat ranges).
Proof.
  intro P. cbn. rewrite (completion_order _ _ _ _ _ P), serial_publishes.
  assert (A : forall t, ok verify t <-> Verified t).
  { intro t. unfold ok, verify, Verified. cbn [error]. rewrite <- replay_bytes_exact.
    destruct (replay_bytes (goal t) (evidence t)); split; congruence. }
  rewrite !Forall_forall. split; intros F t H; apply A, F, H.
Qed.

Example failure_and_missing :
  let x := Task 0 Bot [] in let y := Task 1 Bot [] in
  let z := Task 2 Bot [] in let changed := Task 1 Bot [Byte.x00] in
  let pass := Result [1; 2] None in
  let fail := Result [3; 5] (Some (Denied 4)) in
  let late := Result [6; 7] (Some (Exhausted 8)) in
  let a := (7, [(x,pass);(y,fail)]) in let b := (7, [(z,late)]) in
  let groups := [[x;y];[z]] in
  settle 7 groups [a;b] = Charged x [1;2] (Failed y [3;5] (Denied 4)) /\
  settle 7 groups [a] = settle 7 groups [a;b] /\
  settle 7 groups [(6,snd a);b] = Missing /\
  settle 7 groups [(7,[(x,pass);(changed,pass)]);b] = Charged x [1;2] Missing /\
  publish (settle 7 groups [(7,[(x,pass);(y,pass)])]) = None /\
  publish (settle 7 [[x]] [(7,[(x,pass)]);b]) = None.
Proof. repeat split. Qed.


End Ordered.

End MiniCore.
