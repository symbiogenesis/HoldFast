(* SPDX-License-Identifier: Apache-2.0 *)

(* Replay the [arithmetic recognizer](../toolchain/minicic_arithmetic.py)
   on the [resident syntax](minicic_core.v#node). The symbol table in
   [the exporter](../toolchain/minicic_core.py) reserves 0 through 13. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
Require Import minicic_core.
Import ListNotations MiniCore.Fusion.Resident.

Module Arithmetic.

Definition number := Family 0.
Definition boolean := Family 1.
Definition zero := Construct 0 0.
Definition succ := Construct 0 1.
Definition bit (b : bool) := Construct 1 (if b then 0 else 1).
Fixpoint numeral n := match n with 0 => zero | S m => Apply succ (numeral m) end.

Definition declaration := (nat * node * node * bool)%type.
Definition layout := (nat * nat * node * list (nat * node * nat) *
                      option (nat * nat) * option (nat * nat))%type.
Record prefix := Prefix {
  numbers : option layout;
  booleans : option layout;
  defs : nat -> option declaration
}.

Definition naturals : layout :=
  (0,0,Universe 0,[(2,number,0);(3,Product 6 number number,1)],Some (0,0),Some (0,1)).
Definition bits : layout :=
  (1,0,Universe 0,[(4,boolean,0);(5,boolean,0)],Some (1,0),Some (1,1)).

(* Independent trees for [the four definitions](../toolchain/MapKernel.v).
   The variable indices count the arguments, recursive binder and
   any predecessor introduced by a branch. *)
Definition cases t ty z s :=
  Inspect 0 t (Lambda 9 number ty) (Arm 0 z (Arm 1 s Done)) true.
Definition binary (recursive : bool) i ty body : declaration :=
  let t := Product 7 number (Product 8 number ty) in
  let f := Lambda 7 number (Lambda 8 number body) in
  (i,t,if recursive then Recursive i 0 t f else f,false).

Inductive operation := Add | Le | Lt | Eq.
Definition symbol op := match op with Add => 10 | Le => 11 | Lt => 12 | Eq => 13 end.
Definition smaller := cases (Local 1) boolean (bit false) (Apply (Apply (Local 4) (Local 1)) (Local 0)).
Definition template op :=
  match op with
  | Add => binary true 10 number
      (cases (Local 1) number (Local 0) (Apply succ (Apply (Apply (Local 3) (Local 0)) (Local 1))))
  | Le => binary true 11 boolean (cases (Local 1) boolean (bit true) smaller)
  | Lt => binary false 12 boolean (Apply (Apply (Constant 11) (Apply succ (Local 1))) (Local 0))
  | Eq => binary true 13 boolean
      (cases (Local 1) boolean (cases (Local 0) boolean (bit true) (bit false)) smaller)
  end.

Fixpoint node_dec (x y : node) : {x = y} + {x <> y}
with arms_dec (x y : branches) : {x = y} + {x <> y}.
Proof.
  - decide equality; auto using Nat.eq_dec, Bool.bool_dec.
  - decide equality; auto using Nat.eq_dec.
Defined.

Definition decl_dec (x y : option declaration) : {x = y} + {x <> y}.
Proof. unfold declaration. repeat first [apply node_dec | decide equality]. Defined.

Definition layout_dec (x y : option layout) : {x = y} + {x <> y}.
Proof. unfold layout. repeat first [apply node_dec | decide equality]. Defined.

Definition exact {T : Type} (dec : forall x y : T, {x = y} + {x <> y}) x y :=
  if dec x y then true else false.
Lemma exact_iff {T} dec (x y : T) : exact dec x y = true <-> x = y.
Proof. unfold exact. destruct (dec x y); intuition discriminate. Qed.

Definition matches e op := exact decl_dec (defs e (symbol op)) (Some (template op)).
Definition checked e op :=
  exact layout_dec (numbers e) (Some naturals) && matches e op &&
  match op with
  | Add => true
  | Lt => exact layout_dec (booleans e) (Some bits) && matches e Le
  | _ => exact layout_dec (booleans e) (Some bits)
  end.

Definition Declared e op :=
  numbers e = Some naturals /\ defs e (symbol op) = Some (template op) /\
  (op <> Add -> booleans e = Some bits) /\
  (op = Lt -> defs e 11 = Some (template Le)).

Theorem checked_exact e op : checked e op = true <-> Declared e op.
Proof.
  unfold checked, Declared, matches. destruct op;
    rewrite ?andb_true_iff, ?exact_iff; cbn [symbol]; intuition congruence.
Qed.

Definition reserve := 6 * (128 + 2) + 4.

(* A finite derivation accounts for every alias expansion and addition.
   Its last two indices are the visits and reduction allowance required. *)
Inductive Reads (e : prefix) : node -> nat -> nat -> nat -> Prop :=
| ReadZero : Reads e zero 0 1 1
| ReadSucc t n v c : Reads e t n v c ->
    Reads e (Apply succ t) (S n) (S v) (S c)
| ReadAlias i t n v c : defs e i = Some (i,number,t,false) -> Reads e t n v c ->
    Reads e (Constant i) n (S v) (S c)
| ReadPlus a b x y v w c d : defs e 10 = Some (template Add) ->
    Reads e a x v c -> Reads e b y w d ->
    Reads e (Apply (Apply (Constant 10) a) b) (x+y) (S (v+w)) (S (reserve+c+d)).

Inductive Stack (e : prefix) : list node -> nat -> nat -> nat -> Prop :=
| Empty : Stack e [] 0 0 0
| Push t rest x y v w c d : Reads e t x v c -> Stack e rest y w d ->
    Stack e (t::rest) (x+y) (v+w) (c+d).

Definition expand e t : option (nat * nat * list node) :=
  match t with
  | Construct 0 0 => Some (0,1,[])
  | Apply (Construct 0 1) a => Some (1,1,[a])
  | Constant i =>
      match defs e i with
      | Some (j, Family 0, a, false) => if Nat.eqb i j then Some (0,1,[a]) else None
      | _ => None
      end
  | Apply (Apply (Constant 10) a) b =>
      if matches e Add then Some (0,S reserve,[a;b]) else None
  | _ => None
  end.

Fixpoint scan e visits budget value pending : option nat :=
  match pending with
  | [] => Some value
  | t::rest =>
      match visits, expand e t with
      | S k, Some (inc,cost,args) =>
          if (cost <=? budget) && (value + inc <=? 128)
          then scan e k (budget-cost) (value+inc) (args ++ rest)
          else None
      | _,_ => None
      end
  end.

Lemma expand_intro e t rest n v c :
  Stack e (t::rest) n v c ->
  exists i k args m w d, expand e t = Some (i,k,args) /\
    Stack e (args ++ rest) m w d /\ n = i+m /\ v = S w /\ c = k+d.
Proof.
  intros H. inversion H; subst. match goal with R : Reads _ _ _ _ _ |- _ => inversion R; subst end.
  - exists 0,1,[]. do 3 eexists. split; [reflexivity|]. split; [eassumption|]. lia.
  - exists 1,1,[t0]. do 3 eexists. split; [reflexivity|].
    split; [simpl; econstructor; eassumption|]. lia.
  - exists 0,1,[t0]. do 3 eexists. split.
    + cbn [expand]. match goal with D : defs _ _ = _ |- _ => rewrite D, Nat.eqb_refl end. reflexivity.
    + split; [simpl; econstructor; eassumption|]. lia.
  - exists 0,(S reserve),[a;b]. do 3 eexists. split.
    + assert (A : matches e Add = true) by (apply exact_iff; assumption).
      cbn [expand]. now rewrite A.
    + split; [simpl; econstructor; [eassumption|econstructor; eassumption]|]. lia.
Qed.

Lemma expand_cases e t i k args :
  expand e t = Some (i,k,args) ->
  (t = zero /\ i = 0 /\ k = 1 /\ args = []) \/
  (exists a, t = Apply succ a /\ i = 1 /\ k = 1 /\ args = [a]) \/
  (exists j a, t = Constant j /\ defs e j = Some (j,number,a,false) /\
     i = 0 /\ k = 1 /\ args = [a]) \/
  (exists a b, t = Apply (Apply (Constant 10) a) b /\ defs e 10 = Some (template Add) /\
     i = 0 /\ k = S reserve /\ args = [a;b]).
Proof.
  unfold expand. destruct t; try discriminate.
  - destruct (defs e name) as [[[[j ty] body] opaque]|] eqn:H; try discriminate.
    destruct ty; try discriminate. destruct name0, opaque; try discriminate.
    destruct (name =? j) eqn:E; try discriminate. apply Nat.eqb_eq in E. subst j.
    intros [= <- <- <-]. right; right; left. exists name,body. auto.
  - destruct name, number0; try discriminate. intros [= <- <- <-]. left. auto.
  - destruct t1; try discriminate.
    + destruct name, number0 as [|[|]]; try discriminate.
      intros [= <- <- <-]. right; left. exists t2. auto.
    + destruct t1_1; try discriminate.
      do 10 (destruct name; [discriminate|]). destruct name; [|discriminate].
      destruct (matches e Add) eqn:H; try discriminate. apply exact_iff in H.
      intros [= <- <- <-]. right; right; right. exists t1_2,t2. repeat split. exact H.
Qed.

Lemma expand_elim e t rest i k args m w d :
  expand e t = Some (i,k,args) -> Stack e (args ++ rest) m w d ->
  Stack e (t::rest) (i+m) (S w) (k+d).
Proof.
  intro H. apply expand_cases in H.
  destruct H as [(-> & -> & -> & ->) | [(a & -> & -> & -> & ->) |
    [(j & a & -> & D & -> & -> & ->) | (a & b & -> & D & -> & -> & ->)]]];
    cbn [app]; intro R.
  - exact (Push _ _ _ _ _ _ _ _ _ (ReadZero e) R).
  - inversion R; subst. exact (Push _ _ _ _ _ _ _ _ _ (ReadSucc _ _ _ _ _ H1) H5).
  - inversion R; subst. exact (Push _ _ _ _ _ _ _ _ _ (ReadAlias _ _ _ _ _ _ D H1) H5).
  - inversion R; subst. match goal with S : Stack _ (_::_) _ _ _ |- _ => inversion S; subst end.
    replace (S reserve + (c + (c0+d))) with (S (reserve + (c + (c0+d)))) by reflexivity.
    rewrite Nat.add_0_l, !Nat.add_assoc.
    exact (Push _ _ _ _ _ _ _ _ _ (ReadPlus _ _ _ _ _ _ _ _ _ D H1 H2) H7).
Qed.

Theorem scan_exact e visits : forall budget value pending result, value <= 128 ->
  (scan e visits budget value pending = Some result <->
   exists n v c, Stack e pending n v c /\ v <= visits /\ c <= budget /\
     value + n = result /\ result <= 128).
Proof.
  induction visits as [|visits IH]; intros budget value [|t rest] result B.
  all: try (split; [intros [= <-]; exists 0,0,0; split; [constructor|lia] |
    intros (n & v & c & H & L); inversion H; subst; cbn; f_equal; lia]).
  - split; [discriminate|]. intros (n & v & c & H & L).
    apply expand_intro in H. destruct H as (i & k & args & m & w & d & _ & _ & F). lia.
  - split.
    + cbn [scan]. destruct (expand e t) as [[[i k] args]|] eqn:E; try discriminate.
      destruct ((k <=? budget) && (value + i <=? 128)) eqn:F; try discriminate.
      rewrite andb_true_iff, !Nat.leb_le in F. rewrite IH by lia.
      intros (m & w & d & R & G). exists (i+m),(S w),(k+d).
      split; [eapply expand_elim; eassumption|lia].
    + intros (n & v & c & H & L). apply expand_intro in H.
      destruct H as (i & k & args & m & w & d & E & R & F).
      assert (G : (k <=? budget) && (value + i <=? 128) = true)
        by (rewrite andb_true_iff, !Nat.leb_le; lia).
      cbn [scan]. rewrite E,G. apply IH; [lia|]. exists m,w,d. split; [exact R|lia].
Qed.

Definition literal e budget t := scan e 256 budget 0 [t].
Definition Operand e budget t n :=
  n <= 128 /\ exists v c, Reads e t n v c /\ v <= 256 /\ c <= budget.

Theorem literal_exact e budget t n :
  literal e budget t = Some n <-> Operand e budget t n.
Proof.
  unfold literal, Operand. rewrite scan_exact by lia. split.
  - intros (x & v & c & H & L). inversion H; subst.
    match goal with R : Stack _ [] _ _ _ |- _ => inversion R; subst end.
    rewrite !Nat.add_0_r in *. cbn [Nat.add] in L.
    destruct L as (V & C & <- & N). split; [assumption|]. do 2 eexists. eauto.
  - intros (N & v & c & R & V & C). exists (n+0),(v+0),(c+0).
    split; [exact (Push _ _ _ _ _ _ _ _ _ R (Empty e))|lia].
Qed.

Definition result op x y :=
  match op with
  | Add => numeral (x+y)
  | Le => bit (x <=? y)
  | Lt => bit (x <? y)
  | Eq => bit (x =? y)
  end.
Definition fits op x y := match op with Add => x + y <=? 128 | _ => true end.

Definition reduce e op a b fuel :=
  let budget := Nat.div2 (fuel - reserve) in
  if (reserve <=? fuel) && checked e op then
    match literal e budget a, literal e budget b with
    | Some x, Some y => if fits op x y then Some (result op x y) else None
    | _,_ => None
    end
  else None.

Theorem reduce_exact e op a b fuel r :
  reduce e op a b fuel = Some r <->
  Declared e op /\ reserve <= fuel /\
  exists x y, Operand e (Nat.div2 (fuel - reserve)) a x /\
    Operand e (Nat.div2 (fuel - reserve)) b y /\ (op = Add -> x+y <= 128) /\
    r = result op x y.
Proof.
  assert (F : forall x y, fits op x y = true <-> (op = Add -> x+y <= 128)).
  { destruct op; intros; cbn [fits]; rewrite ?Nat.leb_le; intuition discriminate. }
  unfold reduce. split.
  - destruct ((reserve <=? fuel) && checked e op) eqn:G; try discriminate.
    rewrite andb_true_iff, Nat.leb_le, checked_exact in G.
    destruct (literal e _ a) as [x|] eqn:A; try discriminate.
    destruct (literal e _ b) as [y|] eqn:B; try discriminate.
    destruct (fits op x y) eqn:C; try discriminate.
    intros [= <-]. split; [tauto|]. split; [tauto|]. exists x,y.
    rewrite <- !literal_exact, <- F. auto.
  - intros (D & L & x & y & A & B & C & ->).
    apply checked_exact in D. apply Nat.leb_le in L. apply F in C.
    apply literal_exact in A. apply literal_exact in B. now rewrite L,D,A,B,C.
Qed.

Lemma half_budget n : 2 * Nat.div2 n <= n.
Proof. revert n. fix IH 1. intros [|[|n]]; cbn [Nat.div2]; [lia|lia|]. specialize (IH n). lia. Qed.

(* Even when aliases share subtrees, charge each use separately. *)
Theorem charged e op a b fuel r : reduce e op a b fuel = Some r ->
  exists x y v w c d, Reads e a x v c /\ Reads e b y w d /\
    v + w <= 512 /\ reserve + c + d <= fuel /\ r = result op x y.
Proof.
  rewrite reduce_exact. intros (_ & L & x & y & (_ & v & c & A & V & C) &
    (_ & w & d & B & W & D) & _ & E).
  exists x,y,v,w,c,d.
  pose proof (half_budget (fuel-reserve)). repeat split; auto; lia.
Qed.

(* A later extension of the prefix must preserve the actual declarations,
   including those reached transitively through a transparent alias. *)
Definition Extends e f :=
  numbers f = numbers e /\ booleans f = booleans e /\
  forall i d, defs e i = Some d -> defs f i = Some d.

Lemma reads_extend e f t x v c : Extends e f -> Reads e t x v c -> Reads f t x v c.
Proof.
  intros (_ & _ & D) R. induction R; econstructor; eauto.
Qed.

Theorem stable e f op a b fuel more r :
  Extends e f -> fuel <= more -> reduce e op a b fuel = Some r -> reduce f op a b more = Some r.
Proof.
  intros E L. rewrite !reduce_exact.
  intros ((N & D & B & H) & G & x & y & (X & v & c & A & V & C) &
    (Y & w & d & T & W & K) & P & R).
  split.
  - destruct E as (U & J & M). unfold Declared. rewrite U,J. eauto 8.
  - split; [lia|]. exists x,y. enough (F : Nat.div2 (fuel-reserve) <= Nat.div2 (more-reserve))
      by (unfold Operand; repeat split; eauto 9 using reads_extend, Nat.le_trans).
    apply Nat.div2_le_mono. lia.
Qed.

Record event := Event {
  before : prefix;
  owner : nat;
  op : operation;
  left : node;
  right : node;
  fuel : nat;
  answer : node
}.

Definition option_dec (x y : option node) : {x = y} + {x <> y}.
Proof. decide equality. apply node_dec. Defined.

Definition agrees ev :=
  exact option_dec
    (reduce (before ev) (op ev) (left ev) (right ev) (fuel ev)) (Some (answer ev)).

Definition Valid ev :=
  reduce (before ev) (op ev) (left ev) (right ev) (fuel ev) = Some (answer ev).

Theorem transcript rows : forallb agrees rows = true <-> Forall Valid rows.
Proof.
  unfold agrees, Valid. rewrite forallb_forall, Forall_forall. setoid_rewrite exact_iff. reflexivity.
Qed.

(* A reduction derivation counts contractions in the underlying syntax.
   Congruence and composition add no contractions. Each recursive
   unfolding requires a constructor at the structural argument. *)
Module Conversion.

Definition call f a b := Apply (Apply f a) b.
Definition implementation op := snd (fst (template op)).

Inductive Steps (e : prefix) : node -> node -> nat -> Prop :=
| Same t : Steps e t t 0
| Delta i ty t : defs e i = Some (i,ty,t,false) -> Steps e (Constant i) t 1
| Beta i ty t a : Steps e (Apply (Lambda i ty t) a) (replace 0 a t) 1
| Unroll i ty t x : Steps e (Apply (Recursive i 0 ty t) (numeral x))
    (Apply (replace 0 (Recursive i 0 ty t) t) (numeral x)) 1
| CaseZero m z s : Steps e (Inspect 0 zero m (Arm 0 z (Arm 1 s Done)) true) z 1
| CaseSucc m z s x : Steps e (Inspect 0 (Apply succ x) m (Arm 0 z (Arm 1 s Done)) true)
    (replace 0 x s) 1
| Function a b x c : Steps e a b c -> Steps e (Apply a x) (Apply b x) c
| Argument f a b c : Steps e a b c -> Steps e (Apply f a) (Apply f b) c
| Then a b d i j : Steps e a b i -> Steps e b d j -> Steps e a d (i+j)
| Allow a b i j : Steps e a b i -> i <= j -> Steps e a b j.

Lemma closed_numeral n f d : walk f d (numeral n) = numeral n.
Proof. induction n; [reflexivity|]. cbn [numeral succ walk]. now rewrite IHn. Qed.

Ltac normalize :=
  cbn [replace replace_var shift walk walk_arms Nat.add Nat.sub Nat.ltb Nat.leb Nat.eqb
       cases smaller number boolean bit succ];
  unfold replace, shift in *;
  repeat (rewrite closed_numeral;
    cbn [replace replace_var shift walk walk_arms Nat.add Nat.sub Nat.ltb Nat.leb Nat.eqb]).

Ltac unfold_binary :=
  unfold call, implementation, template, binary; cbn [fst snd];
  eapply Then; [apply Function, Unroll|];
  eapply Then; [apply Function, Beta|];
  eapply Then; [apply Beta|]; normalize.

Lemma add_steps e x y : Steps e (call (implementation Add) (numeral x) (numeral y))
    (numeral (x+y)) (4 * S x).
Proof.
  induction x as [|x IH].
  - replace (4 * S 0) with (1+(1+(1+(1+0)))) by reflexivity. unfold_binary.
    apply CaseZero.
  - replace (4 * S (S x)) with (1+(1+(1+(1+4*S x)))) by lia.
    unfold_binary. eapply Allow.
    + eapply Then; [apply CaseSucc|]. normalize. apply Argument. exact IH.
    + lia.
Qed.

Lemma le_steps e x y : Steps e (call (implementation Le) (numeral x) (numeral y))
    (bit (x <=? y)) (5 * S x).
Proof.
  revert y; induction x as [|x IH]; intros [|y]; eapply Allow;
    [unfold_binary; apply CaseZero |lia
    |unfold_binary; apply CaseZero |lia
    |unfold_binary; eapply Then; [apply CaseSucc|]; normalize; apply CaseZero |lia
    |unfold_binary; eapply Then; [apply CaseSucc|]; normalize;
       eapply Then; [apply CaseSucc|]; normalize; exact (IH y) |lia].

Qed.

Lemma eq_steps e x y : Steps e (call (implementation Eq) (numeral x) (numeral y))
    (bit (x =? y)) (5 * S x).
Proof.
  revert y; induction x as [|x IH]; intros [|y]; eapply Allow.
  - unfold_binary. eapply Then; [apply CaseZero|]. apply CaseZero.
  - lia.
  - unfold_binary. eapply Then; [apply CaseZero|]. apply CaseSucc.
  - lia.
  - unfold_binary. eapply Then; [apply CaseSucc|]. normalize. apply CaseZero.
  - lia.
  - unfold_binary. eapply Then; [apply CaseSucc|]. normalize.
    eapply Then; [apply CaseSucc|]. normalize. exact (IH y).
  - lia.
Qed.


Lemma definition_steps e op a b :
  defs e (symbol op) = Some (template op) ->
  Steps e (call (Constant (symbol op)) a b) (call (implementation op) a b) 1.
Proof.
  intro D. apply Function, Function. destruct op; eapply Delta; exact D.
Qed.

Lemma lt_steps e x y : defs e 11 = Some (template Le) ->
  Steps e (call (implementation Lt) (numeral x) (numeral y))
    (bit (x <? y)) (3 + 5 * S (S x)).
Proof.
  intro D. unfold call, implementation, template, binary; cbn [fst snd].
  eapply Allow.
  - eapply Then; [apply Function, Beta|]. eapply Then; [apply Beta|]. normalize.
    eapply Then; [exact (definition_steps e Le (numeral (S x)) (numeral y) D)|].
    exact (le_steps e (S x) y).
  - lia.
Qed.

Lemma primitives e op x y :
  defs e (symbol op) = Some (template op) ->
  (op = Lt -> defs e 11 = Some (template Le)) -> x <= 128 ->
  Steps e (call (Constant (symbol op)) (numeral x) (numeral y)) (result op x y) reserve.
Proof.
  intros D H B. eapply Allow with (i:=1+(3+5*S (S x))).
  - eapply Then; [apply definition_steps; exact D|].
    destruct op; cbn [result].
    + eapply Allow; [apply add_steps|lia].
    + eapply Allow; [apply le_steps|lia].
    + apply lt_steps, H. reflexivity.
    + eapply Allow; [apply eq_steps|lia].
  - unfold reserve. lia.
Qed.

Lemma read_steps e t x v c : Reads e t x v c -> x <= 128 -> Steps e t (numeral x) c.
Proof.
  induction 1; intro L.
  - eapply Allow; [constructor|lia].
  - eapply Allow; [apply Argument, IHReads; lia|lia].
  - eapply Then with (i:=1) (j:=c); [eapply Delta; eassumption|]. now apply IHReads.
  - eapply Allow.
    + eapply Then; [apply Function, Argument, IHReads1; lia|].
      eapply Then; [apply Argument, IHReads2; lia|].
      apply (primitives e Add x y); [assumption|discriminate|lia].
    + lia.
Qed.

Theorem shortcut e op a b fuel r : reduce e op a b fuel = Some r ->
  Steps e (call (Constant (symbol op)) a b) r fuel.
Proof.
  intro H. pose proof (proj1 (reduce_exact _ _ _ _ _ _) H) as K.
  destruct K as ((_ & D & _ & L) & F & x & y & (X & v & c & A & _ & C) &
    (Y & w & d & B & _ & G) & _ & ->).
  eapply Allow.
  - eapply Then; [apply Function, Argument; exact (read_steps _ _ _ _ _ A X)|].
    eapply Then; [apply Argument; exact (read_steps _ _ _ _ _ B Y)|].
    apply primitives; assumption.
  - pose proof (half_budget (fuel-reserve)). lia.
Qed.

Definition Converts ev := Steps (before ev)
  (call (Constant (symbol (op ev))) (left ev) (right ev)) (answer ev) (fuel ev).

Theorem calls rows : forallb agrees rows = true -> Forall Converts rows.
Proof.
  rewrite transcript, !Forall_forall. intros H ev I. apply shortcut, H. exact I.
Qed.

End Conversion.

End Arithmetic.
