(* SPDX-License-Identifier: Apache-2.0 *)
(* Resolved [local expressions and commands](../../docs/language/reference.md#contracts).
   Slots are numbered from zero. Ghost cases additionally see the saved
   enclosing measures. A word literal carries its width, including leading zeros. *)
From Stdlib Require Import List Bool Arith Lia.
Require Import source_contracts source_contracts_manifest source_contracts_locals
  source_contracts_tables source_contracts_rank.
Import ListNotations Contracts.

Module LocalSource.

Fixpoint slots fields : Locals.store fields -> list (list bool) :=
  match fields with
  | [] => fun _ => []
  | n::tail => fun s => Locals.word n (fst s) :: slots tail (snd s)
  end.

Definition literal (value : list bool) (xs : list (list bool)) index :=
  match nth_error xs index with
  | None => false
  | Some actual => if list_eq_dec Bool.bool_dec actual value then true else false
  end.

Inductive expr :=
| BoolVal (b : bool)
| Equals (slot : nat) (value : list bool)
| Not (p : expr)
| Both (p q : expr)
| Either (p q : expr)
| Same (p q : expr).

Fixpoint eval (p : expr) xs : bool :=
  match p with
  | BoolVal b => b
  | Equals i w => literal w xs i
  | Not a => negb (eval a xs)
  | Both a b => eval a xs && eval b xs
  | Either a b => eval a xs || eval b xs
  | Same a b => Bool.eqb (eval a xs) (eval b xs)
  end.

Fixpoint expression {fields} (p : Locals.predicate fields) base : expr :=
  match p with
  | Locals.Const _ b => BoolVal b
  | Locals.First n _ v => Equals base (Locals.word n v)
  | Locals.Shift _ _ q => expression q (S base)
  | Locals.And _ a b => Both (expression a base) (expression b base)
  | Locals.Or _ a b => Either (expression a base) (expression b base)
  end.

Lemma literal_exact n x y xs :
  literal (Locals.word n x) (Locals.word n y :: xs) 0 = Finite.same n y x.
Proof.
  unfold literal. cbn [nth_error]. apply Bool.eq_true_iff_eq. rewrite Finite.equal.
  destruct (list_eq_dec _ _ _) as [E|N].
  - split; [|auto]. intro.
    pose proof (Locals.word_read n x []) as R.
    rewrite <- E, Locals.word_read in R. now inversion R.
  - split; [discriminate|intros ->; contradiction].
Qed.

Theorem expressions fields (p : Locals.predicate fields) :
  forall s prefix, eval (expression p (length prefix)) (prefix ++ slots fields s) = Locals.interpret p s.
Proof.
  induction p; intros s prefix; cbn [eval expression Locals.interpret]; try reflexivity.
  - destruct s as [x t]. unfold literal. rewrite nth_error_app2 by lia. rewrite Nat.sub_diag.
    exact (literal_exact n value x (slots rest t)).
  - destruct s as [x t]. specialize (IHp t (prefix ++ [Locals.word n x])).
    rewrite length_app, <- app_assoc in IHp. cbn in IHp. now rewrite Nat.add_1_r in IHp.
  - now rewrite IHp1, IHp2.
  - now rewrite IHp1, IHp2.
Qed.

(* The row key records the enclosing positive ranks minus one. A missing
   key or a missing case has a false invariant, never a default permit. *)
Definition cases fields (rows : Tables.block fields) h j :=
  expression (Tables.lookup fields rows h j) 0.

Definition annotation fields (rows : Tables.block fields) : @Contracts.annotation (Locals.store fields) :=
  fun h j s => eval (cases fields rows h j) (slots fields s).

Theorem meaning fields rows h j s :
  annotation fields rows h j s = Locals.interpret (Tables.lookup fields rows h j) s.
Proof. exact (expressions _ _ s []). Qed.

Theorem variant fields rows h n s i :
  Rank.measure (annotation fields rows h) n s = Some i <->
  i <= n /\ Locals.interpret (Tables.lookup fields rows h i) s = true /\
  (forall j, j < i -> Locals.interpret (Tables.lookup fields rows h j) s = false).
Proof.
  rewrite Rank.least. now setoid_rewrite meaning.
Qed.

Fixpoint word_value (bits : list bool) : nat :=
  match bits with
  | [] => 0
  | b::tail => (if b then 1 else 0) + 2 * word_value tail
  end.

Fixpoint encode width (v : nat) : option (Finite.bits width) :=
  match width with
  | 0 => if v =? 0 then Some tt else None
  | S n => option_map (pair (Nat.odd v)) (encode n (Nat.div2 v))
  end.

Lemma encoded width : forall v w,
  encode width v = Some w -> word_value (Locals.word width w) = v.
Proof.
  induction width as [|n IH]; intros v w H; cbn [encode] in H.
  - destruct (v =? 0) eqn:E; [apply Nat.eqb_eq in E; now subst|discriminate].
  - destruct (encode n (Nat.div2 v)) as [tail|] eqn:T; [|discriminate].
    inversion H; subst. cbn [Locals.word fst snd word_value]. rewrite (IH _ _ T).
    pose proof (Nat.div2_odd v) as V. destruct (Nat.odd v); cbn in V; lia.
Qed.

Fixpoint update fields (index v : nat) : Locals.store fields -> option (Locals.store fields) :=
  match fields with
  | [] => fun _ => None
  | n::tail => fun s =>
      match index with
      | 0 => option_map (fun x => (x,snd s)) (encode n v)
      | S i => option_map (pair (fst s)) (update tail i v (snd s))
      end
  end.

Theorem assigned fields : forall i v s t, update fields i v s = Some t ->
  exists word, nth_error (slots fields t) i = Some word /\ word_value word = v /\
    forall k, k <> i -> nth_error (slots fields t) k = nth_error (slots fields s) k.
Proof.
  induction fields as [|n rest IH]; intros i v s t H; [discriminate|].
  destruct i as [|i]; cbn [update] in H.
  - destruct (encode n v) as [x|] eqn:E; [|discriminate]. inversion H; subst.
    exists (Locals.word n x). split; [reflexivity|]. split; [now apply encoded|].
    intros [|k] K; [contradiction|reflexivity].
  - destruct (update rest i v (snd s)) as [u|] eqn:E; [|discriminate]. inversion H; subst.
    destruct (IH _ _ _ _ E) as [w [A [B C]]]. exists w. split; [exact A|].
    split; [exact B|]. intros [|k] K; [reflexivity|]. apply C. lia.
Qed.

Inductive value :=
| Truth (p : expr)
| Number (v : nat)
| Predecessor (slot : nat).

Definition calculate v xs :=
  match v with
  | Truth p => Some (if eval p xs then 1 else 0)
  | Number n => Some n
  | Predecessor i =>
      match option_map word_value (nth_error xs i) with Some (S n) => Some n | _ => None end
  end.

(* Public Boolean summaries use the actual arguments at call entry.
   A failed precondition and an empty reply set both prevent execution. *)
Record interface := Interface {
  requires : list (nat * nat);
  ensures : list nat
}.

Definition same_input (args : list bool) (p : nat * nat) :=
  match nth_error args (fst p), nth_error args (snd p) with
  | Some x,Some y => Bool.eqb x y
  | _,_ => false
  end.

Definition agrees (args : list bool) result i :=
  match nth_error args i with Some x => Bool.eqb result x | None => false end.

Definition accepts_call api args result :=
  forallb (same_input args) (requires api) && forallb (agrees args result) (ensures api).

Inductive statement :=
| Stop (k : exit)
| Assign (slot : nat) (v : value)
| Apply (slot : nat) (api : interface) (args : list expr)
| Opaque (permitted : list (expr * exit * expr))
| Then (a b : statement)
| If (g : expr) (a b : statement)
| While (bound : nat) (g : expr) (invariants : list expr) (body : statement).

(* Reconstruct the complete control skeleton, including both arms of
   every conditional and the provider used at each call. *)
Inductive event :=
| Write (slot : nat) | Dispatch (slot : nat) (api : interface)
| Leave (k : exit) | Choice | Yes | No | Join | Head | Back.

Fixpoint inventory c : list event :=
  match c with
  | Stop Next => []
  | Stop k => [Leave k]
  | Assign i _ => [Write i]
  | Apply i api _ => [Dispatch i api]
  | Opaque _ => [Choice]
  | Then a b => inventory a ++ inventory b
  | If _ a b => Yes :: inventory a ++ No :: inventory b ++ [Join]
  | While _ _ _ b => Head :: inventory b ++ [Back]
  end.

Fixpoint strip c :=
  match c with
  | Then a b => Then (strip a) (strip b)
  | If p a b => If p (strip a) (strip b)
  | While n p _ b => While n p [] (strip b)
  | _ => c
  end.

Theorem structure c : inventory (strip c) = inventory c.
Proof. induction c; cbn; congruence. Qed.

Section Source.
Context (fields : list nat).
Local Abbreviation state := (Locals.store fields).

Definition matches_exit (a b : exit) :=
  match a,b with
  | Next,Next | Return,Return | Error,Error | Continue,Continue | Break,Break => true
  | _,_ => false
  end.

Definition permits (rows : list (expr * exit * expr)) (s : state) k t :=
  existsb (fun row => let '(pre,e,post) := row in
    matches_exit k e && eval pre (slots fields s) && eval post (slots fields t)) rows.

Definition guard p (s : state) := Some (eval p (slots fields s)).

Definition arguments args s := map (fun p => eval p (slots fields s)) args.

Definition responds slot api args s result t :=
  accepts_call api (arguments args s) result = true /\
  update fields slot (if result then 1 else 0) s = Some t.

Definition responses slot api args s : list (exit * state) :=
  flat_map (fun b =>
    if accepts_call api (arguments args s) b then
      match update fields slot (if b then 1 else 0) s with Some t => [(Next,t)] | None => [] end
    else []) [false;true].

Lemma included slot api args s k t :
  In (k,t) (responses slot api args s) <->
  k = Next /\ exists b, responds slot api args s b t.
Proof.
  unfold responses, responds. rewrite in_flat_map. split.
  - intros [b [_ H]].
    destruct (accepts_call api (arguments args s) b) eqn:A; [|contradiction].
    destruct (update fields slot (if b then 1 else 0) s) as [u|] eqn:E; [|contradiction].
    destruct H as [H|[]]. inversion H; subst. split; [reflexivity|]. exists b; auto.
  - intros [-> [b [A U]]]. exists b. split; [destruct b; cbn; tauto|].
    rewrite A, U. now left.
Qed.

Fixpoint lower (c : statement) : @code state unit :=
  match c with
  | Stop k => Call (fun s => [(k,s)])
  | Assign i v => Call (fun s =>
      match calculate v (slots fields s) with
      | Some x => match update fields i x s with Some t => [(Next,t)] | None => [] end
      | None => []
      end)
  | Apply i api args => Call (responses i api args)
  | Opaque rows => Call (Manifest.public (Locals.stores fields) (permits rows))
  | Then a b => Sequence (lower a) (lower b)
  | If p a b => Branch (guard p) (lower a) (lower b)
  | While n p inv b => Loop n (fun s =>
      if forallb (fun a => eval a (slots fields s)) inv then guard p s else None) tt (lower b)
  end.

Theorem application slot api args s Q :
  safe (run (lower (Apply slot api args)) s) Q <->
  (exists b t, responds slot api args s b t) /\
  forall b t, responds slot api args s b t -> Q Next t.
Proof.
  cbn [lower run]. rewrite safe_call. unfold ready. split.
  - intros [N A]. split.
    + assert (exists k t, In (k,t) (responses slot api args s)) as H.
      { destruct (responses slot api args s) as [|[k t] xs]; [contradiction|].
        exists k,t; now left. }
      destruct H as [k [t H]]. apply included in H. destruct H as [_ [b E]]. eauto.
    + intros b t H. apply A, included. eauto.
  - intros [[b [t H]] A]. split.
    + intro E. assert (In (Next,t) (responses slot api args s)) by (apply included; eauto).
      rewrite E in H0. contradiction.
    + intros k u I. apply included in I. destruct I as [-> [v V]]. now apply (A v).
Qed.

Theorem public rows s Q :
  safe (run (lower (Opaque rows)) s) Q <->
  (exists k t, permits rows s k t = true) /\ (forall k t, permits rows s k t = true -> Q k t).
Proof. apply Manifest.opaque, Locals.exhaustive. Qed.

Definition execute c := Manifest.expand (lower c).
Theorem simulation c s : execute c s = run (lower c) s.
Proof. apply Manifest.expansion. Qed.

Lemma map_equal (xs : @outcomes state) f g Q :
  safe xs Q ->
  (forall k t, Q k t -> f k t = g k t) ->
  chain xs f = chain xs g.
Proof.
  intros H E. induction xs as [|[[k t]|] xs IH]; [reflexivity| |].
  - cbn [chain flat_map]. rewrite (E k t (H _ (or_introl eq_refl))).
    f_equal. apply IH. intros o I. apply H. now right.
  - exact (False_rect _ (H None (or_introl eq_refl))).
Qed.

(* Erase the authored invariant checks only after proving they hold.
   This preserves the whole ordered outcome list, not merely success. *)
Theorem erasure c : forall s Q,
  safe (execute c s) Q -> execute (strip c) s = execute c s.
Proof.
  setoid_rewrite simulation. induction c as [| | | |a A b B|p a A b B|n p inv b B];
    intros s Q H; try reflexivity.
  - cbn [strip lower] in *. apply safe_seq in H. cbn [run].
    rewrite (A _ _ H). eapply map_equal; [exact H|].
    intros [] t T; try reflexivity. exact (B _ _ T).
  - cbn [strip lower run] in *. apply safe_select in H.
    unfold select, split_guard, guard in *. destruct (eval p (slots fields s)); [apply A with Q|apply B with Q]; exact H.
  - cbn [strip lower run] in *. induction n as [|n IH] in s,H |- *.
    + apply safe_zero in H. unfold split_guard in H.
      cbn [iterate]. unfold select.
      destruct (forallb _ inv) eqn:E; [|contradiction]. reflexivity.
    + apply safe_loop in H. unfold split_guard in H.
      cbn [iterate]. unfold select at 1 2.
      destruct (forallb _ inv) eqn:E; [|contradiction].
      unfold guard in *.
      destruct (eval p (slots fields s)); [|reflexivity].
      rewrite (B _ _ H). eapply map_equal; [exact H|].
      intros [] t T; try reflexivity; exact (IH t T).
Qed.

Definition output c q := Tables.output fields (lower c) q.
Theorem relative (P : state -> Prop) c Q q (R : represents q Q) :
  (forall s, P s -> safe (execute c s) Q) <->
  derives P (lower c) Q /\
  erase (Tables.load fields (output c q)) = lower c /\
  Rank.certified P (Tables.load fields (output c q)) [] Q.
Proof.
  unfold output. setoid_rewrite simulation. fold (valid P (lower c) Q).
  rewrite (Contracts.relative P _ _ q R), <- (Rank.derived fields P (lower c) Q q R).
  tauto.
Qed.
End Source.
End LocalSource.
