(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
Require Import relational_ifc.
Import ListNotations RelationalIFC.

(* [Typed lowering](../../docs/extensions/quotients-relational-sessions.md#typed-lowering)
   of [stateful programs](relational_ifc.v#MStmt). *)
Module IfcLowering.

(* A slot names both a bank and an index. The unused slots in the frame
   need not agree, except for the public bank in the two-run theorem. *)
Definition Frame := SecLabel -> nat -> nat.
Definition read (lbl : LabelEnv) (f : Frame) : Store := fun x => f (lbl x) x.
Definition put (f : Frame) (bank : SecLabel) (x value : nat) : Frame :=
  fun b => match bank, b with
           | Public, Public | Secret, Secret => update_store (f b) x value
           | _, _ => f b
           end.

Definition represents (lbl : LabelEnv) (f : Frame) (st : Store) :=
  forall x, f (lbl x) x = st x.

Lemma put_represents lbl f st x v :
  represents lbl f st ->
  represents lbl (put f (lbl x) x v) (update_store st x v).
Proof.
  intros H y. unfold put, update_store.
  specialize (H y). destruct (Nat.eqb x y) eqn:E.
  - apply Nat.eqb_eq in E. subst x. destruct (lbl y); unfold update_store;
      rewrite Nat.eqb_refl; reflexivity.
  - destruct (lbl x), (lbl y); unfold update_store; try rewrite E; exact H.
Qed.

Lemma secret_write_preserves_public f x v : put f Secret x v Public = f Public.
Proof. reflexivity. Qed.

(* The operand stack is transient. A transfer must have a derivation from
   the empty stack to exactly one result. Select consumes both arms. *)
Inductive Op :=
| Lit (n : nat)
| Fetch (bank : SecLabel) (x : nat)
| Add
| Select.

Fixpoint execute (ops : list Op) (f : Frame) (stack : list nat) : option (list nat) :=
  match ops with
  | [] => Some stack
  | op :: rest =>
      match op, stack with
      | Lit n, _ => execute rest f (n :: stack)
      | Fetch b x, _ => execute rest f (f b x :: stack)
      | Add, b :: a :: tail => execute rest f ((a + b) :: tail)
      | Select, z :: t :: c :: tail =>
          execute rest f ((if Nat.eqb c 0 then z else t) :: tail)
      | _, _ => None
      end
  end.

Inductive Produces : list Op -> SecLabel -> Prop :=
| P_Lit n : Produces [Lit n] Public
| P_Fetch b x : Produces [Fetch b x] b
| P_Add a b la lb :
    Produces a la -> Produces b lb ->
    Produces (a ++ b ++ [Add]) (sec_join la lb)
| P_Select c t z lc lt lz :
    Produces c lc -> Produces t lt -> Produces z lz ->
    Produces (c ++ t ++ z ++ [Select]) (sec_join lc (sec_join lt lz)).

Fixpoint emit (lbl : LabelEnv) (e : Expr) : list Op :=
  match e with
  | EConst n => [Lit n]
  | EVar x => [Fetch (lbl x) x]
  | EAdd a b => emit lbl a ++ emit lbl b ++ [Add]
  | EMaskSelect c t z => emit lbl c ++ emit lbl t ++ emit lbl z ++ [Select]
  end.

Lemma emit_typed lbl e : Produces (emit lbl e) (label_expr lbl e).
Proof. induction e; cbn; constructor; assumption. Qed.

Lemma emit_exact lbl e f st :
  represents lbl f st ->
  forall rest stack, execute (emit lbl e ++ rest) f stack =
    execute rest f (eval_expr st e :: stack).
Proof.
  intros H. induction e; intros rest stack; cbn.
  - reflexivity.
  - rewrite H. reflexivity.
  - rewrite <- !app_assoc, IHe1, IHe2. reflexivity.
  - rewrite <- !app_assoc, IHe1, IHe2, IHe3. reflexivity.
Qed.

Definition agrees (f g : Frame) := forall x, f Public x = g Public x.

(* A total projection for well-typed operands. The proof below rules out
   both underflow and surplus operands, including inside a masked select. *)
Definition value (ops : list Op) (f : Frame) :=
  match execute ops f [] with Some [n] => n | _ => 0 end.

Lemma value_exact lbl e f st :
  represents lbl f st -> value (emit lbl e) f = eval_expr st e.
Proof.
  intro H. unfold value. pose proof (emit_exact lbl e f st H [] []) as E.
  rewrite app_nil_r in E. rewrite E. reflexivity.
Qed.

Lemma produces_exact ops label :
  Produces ops label -> forall f g, agrees f g ->
  exists a b,
    (forall rest stack, execute (ops ++ rest) f stack = execute rest f (a :: stack)) /\
    (forall rest stack, execute (ops ++ rest) g stack = execute rest g (b :: stack)) /\
    (label = Public -> a = b).
Proof.
  intro HT. induction HT; intros f g H.
  - exists n, n. repeat split; reflexivity.
  - exists (f b x), (g b x). split; [reflexivity|]. split; [reflexivity|].
    intro E. subst. apply H.
  - destruct (IHHT1 f g H) as (u & v & A & B & E).
    destruct (IHHT2 f g H) as (p & q & C & D & F).
    exists (u+p), (v+q). split; [intros; rewrite <- !app_assoc, A, C; reflexivity|].
    split; [intros; rewrite <- !app_assoc, B, D; reflexivity|].
    destruct la, lb; cbn; try discriminate. rewrite (E eq_refl), (F eq_refl). reflexivity.
  - destruct (IHHT1 f g H) as (u & v & A & B & E).
    destruct (IHHT2 f g H) as (p & q & C & D & F).
    destruct (IHHT3 f g H) as (i & j & G & J & K).
    exists (if Nat.eqb u 0 then i else p), (if Nat.eqb v 0 then j else q).
    split; [intros; rewrite <- !app_assoc, A, C, G; reflexivity|].
    split; [intros; rewrite <- !app_assoc, B, D, J; reflexivity|].
    destruct lc, lt, lz; cbn; try discriminate.
    rewrite (E eq_refl), (F eq_refl), (K eq_refl). reflexivity.
Qed.

Lemma public_value ops f g :
  Produces ops Public -> agrees f g -> value ops f = value ops g.
Proof.
  intros T H. destruct (produces_exact _ _ T f g H) as (a & b & A & B & E).
  specialize (A [] []). specialize (B [] []). rewrite app_nil_r in A, B.
  unfold value. rewrite A, B. exact (E eq_refl).
Qed.

(* Branch, loop and memory operands must be public in the target code
   itself. The memory premises range over all starting frames. *)
Inductive Block :=
| Idle
| SetSlot (b : SecLabel) (x : nat) (v : list Op)
| Then (s t : Block)
| Branch (c : list Op) (t z : Block)
| Loop (n : list Op) (body : Block)
| Load (b : SecLabel) (x : nat) (addr : list Op)
| Save (addr v : list Op).

Inductive Typed (ml : MemLabelEnv) : Block -> Prop :=
| T_Idle : Typed ml Idle
| T_Set b x v l :
    Produces v l -> sec_le l b = true -> Typed ml (SetSlot b x v)
| T_Then s t :
    Typed ml s -> Typed ml t -> Typed ml (Then s t)
| T_Branch c t z :
    Produces c Public -> Typed ml t -> Typed ml z -> Typed ml (Branch c t z)
| T_Loop n body :
    Produces n Public -> Typed ml body -> Typed ml (Loop n body)
| T_Load b x addr :
    Produces addr Public -> (forall f, sec_le (ml (value addr f)) b = true) ->
    Typed ml (Load b x addr)
| T_Save addr v l :
    Produces addr Public -> Produces v l ->
    (forall f, sec_le l (ml (value addr f)) = true) -> Typed ml (Save addr v).

Fixpoint lower (lbl : LabelEnv) (s : MStmt) : Block :=
  match s with
  | MSSkip => Idle
  | MSAssign x e => SetSlot (lbl x) x (emit lbl e)
  | MSSeq a b => Then (lower lbl a) (lower lbl b)
  | MSIf c t z => Branch (emit lbl c) (lower lbl t) (lower lbl z)
  | MSRepeat n body => Loop (emit lbl n) (lower lbl body)
  | MSLoad x idx => Load (lbl x) x (emit lbl idx)
  | MSStore idx e => Save (emit lbl idx) (emit lbl e)
  end.

Theorem lower_typed lbl ml pc s :
  MCTTyped lbl ml pc s -> Typed ml (lower lbl s).
Proof.
  intro H. induction H; cbn.
  - constructor.
  - econstructor; [apply emit_typed|]. eapply sec_le_trans; [apply sec_join_ub_r|exact H].
  - constructor; assumption.
  - constructor; try assumption. rewrite <- H. apply emit_typed.
  - constructor; try assumption. rewrite <- H. apply emit_typed.
  - constructor; [rewrite <- H; apply emit_typed|].
    intro f. rewrite (value_exact lbl idx f (read lbl f) (fun _ => eq_refl)). apply H1.
  - econstructor; [rewrite <- H; apply emit_typed|apply emit_typed|].
    intro f. rewrite (value_exact lbl idx f (read lbl f) (fun _ => eq_refl)).
    eapply sec_le_trans; [apply sec_join_ub_r|apply H0].
Qed.

(* The observation records each fixed operand sequence (so every slot
   read is visible), every destination and all loop tests including exit. *)
Inductive Observation :=
| Ops (code : list Op)
| Write (b : SecLabel) (x : nat)
| Source (event : MLeakEvent)
| Again (taken : bool).

Definition Result := ((Frame * Mem) * list Observation)%type.
Definition prepend (t : list Observation) (r : Result) : Result :=
  (fst r, t ++ snd r).

Fixpoint repeat_block (n : nat) (step : Frame -> Mem -> Result)
    (f : Frame) (m : Mem) : Result :=
  match n with
  | 0 => ((f,m), [Again false])
  | S k =>
      let '((g,w),t) := step f m in
      prepend (Again true :: t) (repeat_block k step g w)
  end.

Fixpoint run (s : Block) (f : Frame) (m : Mem) : Result :=
  match s with
  | Idle => ((f,m), [])
  | SetSlot b x v => ((put f b x (value v f),m), [Ops v; Write b x])
  | Then a b =>
      let '((g,w),t) := run a f m in prepend t (run b g w)
  | Branch c t z =>
      let taken := negb (Nat.eqb (value c f) 0) in
      prepend [Ops c; Source (MEvBranch taken)] (run (if taken then t else z) f m)
  | Loop n body =>
      prepend [Ops n] (repeat_block (value n f) (run body) f m)
  | Load b x addr =>
      let i := value addr f in
      ((put f b x (m i),m), [Ops addr; Source (MEvLoadAddr i); Write b x])
  | Save addr v =>
      let i := value addr f in
      ((f,update_mem m i (value v f)), [Ops addr; Ops v; Source (MEvStoreAddr i)])
  end.

(* Functional and observation refinement. *)

Fixpoint project (t : list Observation) : MLeakTrace :=
  match t with
  | [] => []
  | Source e :: rest => e :: project rest
  | _ :: rest => project rest
  end.

Lemma project_app t u : project (t ++ u) = project t ++ project u.
Proof.
  induction t as [|e t IH]; [reflexivity|]. destruct e; cbn; rewrite IH; reflexivity.
Qed.

Definition refines (lbl : LabelEnv) (r : Result) (out : (Store * Mem) * MLeakTrace) :=
  represents lbl (fst (fst r)) (fst (fst out)) /\
  snd (fst r) = snd (fst out) /\ project (snd r) = snd out.

Lemma repeat_refines lbl step eval_body :
  (forall f st m, represents lbl f st -> refines lbl (step f m) (eval_body st m)) ->
  forall n f st m, represents lbl f st ->
  refines lbl (repeat_block n step f m) (eval_mrepeat n eval_body st m).
Proof.
  intros IH. induction n as [|n I]; intros f st m H; cbn.
  - split; [exact H|]. split; reflexivity.
  - specialize (IH f st m H).
    destruct (step f m) as [[g w] t]. destruct (eval_body st m) as [[st' m'] u].
    unfold refines in IH. cbn in IH. destruct IH as (A & E & B). subst w.
    specialize (I g st' m' A).
    destruct (eval_mrepeat n eval_body st' m') as [[st2 m2] v].
    unfold refines in *. cbn in *. destruct I as (C & D & F).
    split; [exact C|]. split; [exact D|]. rewrite project_app, B, F. reflexivity.
Qed.

Theorem lower_refines lbl s :
  forall f st m, represents lbl f st ->
    refines lbl (run (lower lbl s) f m) (eval_mstmt st m s).
Proof.
  induction s; intros f0 st m H; cbn.
  - split; [exact H|]. split; reflexivity.
  - rewrite (value_exact _ _ _ _ H).
    split; [apply put_represents; exact H|]. split; reflexivity.
  - specialize (IHs1 f0 st m H).
    destruct (run (lower lbl s1) f0 m) as [[g w] t].
    destruct (eval_mstmt st m s1) as [[st' m'] u].
    unfold refines in IHs1. cbn in IHs1. destruct IHs1 as (A & E & B). subst w.
    specialize (IHs2 g st' m' A).
    destruct (eval_mstmt st' m' s2) as [[st2 m2] v].
    unfold refines in *. cbn in *. destruct IHs2 as (C & D & F).
    split; [exact C|]. split; [exact D|]. rewrite project_app, B, F. reflexivity.
  - rewrite (value_exact _ _ _ _ H).
    specialize (IHs1 f0 st m H). specialize (IHs2 f0 st m H).
    destruct (Nat.eqb (eval_expr st cond) 0);
      destruct (eval_mstmt st m s1) as [p1 t1];
      destruct (eval_mstmt st m s2) as [p2 t2];
      unfold refines in *; cbn in *;
      destruct IHs1 as (A & B & C); destruct IHs2 as (D & E & F);
      repeat split; first [assumption | f_equal; assumption].
  - rewrite (value_exact _ _ _ _ H).
    exact (repeat_refines _ _ _ IHs _ _ _ _ H).
  - rewrite (value_exact _ _ _ _ H).
    split; [apply put_represents; exact H|]. split; reflexivity.
  - rewrite (value_exact _ _ _ _ H), (value_exact _ _ _ _ H).
    split; [exact H|]. split; reflexivity.
Qed.

(* A separate typing proof over target operations. It covers all typed
   blocks, without assuming that a source compiler emitted them. *)
Definition same (ml : MemLabelEnv) (r1 r2 : Result) :=
  agrees (fst (fst r1)) (fst (fst r2)) /\
  mem_low_equiv ml (snd (fst r1)) (snd (fst r2)) /\ snd r1 = snd r2.

Definition secure (ml : MemLabelEnv) (step : Frame -> Mem -> Result) :=
  forall f m g w, agrees f g -> mem_low_equiv ml m w -> same ml (step f m) (step g w).

Lemma same_prepend ml r1 r2 t :
  same ml r1 r2 -> same ml (prepend t r1) (prepend t r2).
Proof.
  unfold same; cbn. intros (A & B & C). rewrite C. repeat split; assumption.
Qed.

Lemma repeat_secure ml step :
  secure ml step -> forall n, secure ml (repeat_block n step).
Proof.
  intros IH. induction n as [|n I]; intros f m g w A B; cbn.
  - split; [exact A|]. split; [exact B|reflexivity].
  - specialize (IH f m g w A B).
    destruct (step f m) as [[f' m'] t]. destruct (step g w) as [[g' w'] u].
    unfold same in IH. cbn in IH. destruct IH as (C & D & E). subst u.
    apply same_prepend, I; assumption.
Qed.

Lemma put_agrees f g b x a v :
  agrees f g -> (b = Public -> a = v) -> agrees (put f b x a) (put g b x v).
Proof.
  intros H E y. destruct b; [|apply H]. specialize (E eq_refl). subst v.
  cbn. unfold update_store. destruct (Nat.eqb x y); [reflexivity|apply H].
Qed.

Theorem typed_secure ml s :
  Typed ml s -> secure ml (run s).
Proof.
  intro HT. induction HT; intros f m g w A B; cbn.
  - split; [exact A|]. split; [exact B|reflexivity].
  - split; [|split; [exact B|reflexivity]]. apply put_agrees; [exact A|].
    intro E. subst b. destruct l; [apply public_value; assumption|discriminate].
  - specialize (IHHT1 f m g w A B).
    destruct (run s f m) as [[f' m'] u]. destruct (run s g w) as [[g' w'] v].
    unfold same in IHHT1. cbn in IHHT1. destruct IHHT1 as (C & D & E). subst v.
    apply same_prepend, IHHT2; assumption.
  - rewrite (public_value _ _ _ H A). apply same_prepend.
    destruct (negb (Nat.eqb (value c g) 0)); [apply IHHT1|apply IHHT2]; assumption.
  - rewrite (public_value _ _ _ H A). apply same_prepend, repeat_secure; assumption.
  - rewrite (public_value _ _ _ H A).
    split; [|split; [exact B|reflexivity]]. apply put_agrees; [exact A|].
    intro E. subst b. apply B. specialize (H0 g).
    destruct (ml (value addr g)); [reflexivity|discriminate].
  - rewrite (public_value _ _ _ H A). split; [exact A|]. split; [|reflexivity].
    cbn. destruct (ml (value addr g)) eqn:E.
    + specialize (H1 g). rewrite E in H1. destruct l; [|discriminate].
      rewrite (public_value _ _ _ H0 A). apply mem_low_equiv_update_public. exact B.
    + apply mem_low_equiv_update_secret; assumption.
Qed.

(* A producer supplies one total, all-outcomes refinement per decoded
   block. Each outcome must expose the same complete trace and state as
   its structured semantics. There is no second copy in this premise. *)
Definition Machine := Frame -> Mem -> option Result -> Prop.

Definition omni (machine : Machine) (f : Frame) (m : Mem) (post : Result -> Prop) :=
  (exists outcome, machine f m outcome) /\
  forall outcome, machine f m outcome ->
    match outcome with Some r => post r | None => False end.

Definition realizes (machine : Machine) (s : Block) :=
  forall f m, omni machine f m (fun r => r = run s f m).

Definition structured (s : Block) : Machine :=
  fun f m outcome => outcome = Some (run s f m).

Theorem structured_realizes s : realizes (structured s) s.
Proof.
  intros f m. split; [eexists; reflexivity|]. intros outcome E.
  unfold structured in E. subst. reflexivity.
Qed.

Definition redact (f : Frame) : Frame :=
  fun b x => match b with Public => f Public x | Secret => 0 end.
Definition redact_mem (ml : MemLabelEnv) (m : Mem) : Mem :=
  fun a => match ml a with Public => m a | Secret => 0 end.

(* An arbitrary public-only initial state with matching low inputs predicts
   the entire trace. The single execution still computes the real secret
   outputs and checks them against the source semantics. *)
Theorem single_run_certificate lbl ml pc s machine :
  MCTTyped lbl ml pc s ->
  realizes machine (lower lbl s) ->
  forall f st m, represents lbl f st ->
    omni machine f m (fun r =>
      refines lbl r (eval_mstmt st m s) /\
      same ml r (run (lower lbl s) (redact f) (redact_mem ml m))).
Proof.
  intros HT H f st m R. destruct (H f m) as [P E]. split; [exact P|].
  intros [r|] A; specialize (E _ A); [|exact E]. cbn in E. subst r.
  split; [apply lower_refines; exact R|].
  apply typed_secure; [eapply lower_typed; exact HT|intro; reflexivity|].
  intros a Ha. unfold redact_mem. rewrite Ha. reflexivity.
Qed.

Theorem all_outcomes_product lbl ml pc s machine :
  MCTTyped lbl ml pc s ->
  realizes machine (lower lbl s) ->
  forall f m g w, agrees f g -> mem_low_equiv ml m w ->
  omni machine f m (fun r => omni machine g w (same ml r)).
Proof.
  intros HT H f m g w A B.
  destruct (H f m) as [P E]. destruct (H g w) as [Q F]. split; [exact P|].
  intros [r|] R; specialize (E _ R); [|exact E]. cbn in E. subst r.
  split; [exact Q|]. intros [u|] U; specialize (F _ U); [|exact F]. cbn in F. subst u.
  apply typed_secure; [eapply lower_typed; exact HT|exact A|exact B].
Qed.

(* The address representation of a named region is a fixed residue
   class. No allocation, machine-word bounds or capability is implicit. *)
Fixpoint scale (width : nat) (e : Expr) :=
  match width with
  | 0 => EConst 0
  | S w => EAdd e (scale w e)
  end.

Definition address (regions : list SecLabel) (r : nat) (e : Expr) :=
  EAdd (EConst r) (scale (length regions) e).

Definition region_labels (regions : list SecLabel) : MemLabelEnv :=
  fun a => nth (a mod length regions) regions Secret.

Lemma eval_address regions r e st :
  eval_expr st (address regions r e) = r + length regions * eval_expr st e.
Proof.
  unfold address. cbn. f_equal. induction (length regions); cbn; [reflexivity|].
  rewrite IHn. reflexivity.
Qed.

Lemma address_residue regions r e st :
  r < length regions ->
  eval_expr st (address regions r e) mod length regions = r.
Proof.
  intro H. rewrite eval_address, Nat.mul_comm, Nat.Div0.mod_add.
  apply Nat.mod_small. exact H.
Qed.

Theorem distinct_regions regions i j x y st st' :
  i < length regions -> j < length regions -> i <> j ->
  eval_expr st (address regions i x) <> eval_expr st' (address regions j y).
Proof.
  intros I J D E. apply D.
  rewrite <- (address_residue regions i x st I), <- (address_residue regions j y st' J).
  rewrite E. reflexivity.
Qed.

Theorem same_region_offset regions i x y st st' :
  i < length regions ->
  eval_expr st (address regions i x) = eval_expr st' (address regions i y) ->
  eval_expr st x = eval_expr st' y.
Proof.
  intros H E. rewrite !eval_address, Nat.add_cancel_l, Nat.mul_cancel_l in E.
  - exact E.
  - intro N. rewrite N in H. exact (Nat.nlt_0_r i H).
Qed.

Lemma public_address lbl regions i e :
  label_expr lbl e = Public -> label_expr lbl (address regions i e) = Public.
Proof.
  intro H. unfold address. cbn. induction (length regions); cbn; [reflexivity|].
  rewrite H. destruct (label_expr lbl (scale n e)); [reflexivity|discriminate].
Qed.

Lemma load_region lbl regions dst r e :
  r < length regions ->
  label_expr lbl e = Public ->
  sec_le (nth r regions Secret) (lbl dst) = true ->
  MCTTyped lbl (region_labels regions) Public (MSLoad dst (address regions r e)).
Proof.
  intros H A B. constructor; [apply public_address; exact A|destruct (lbl dst); reflexivity|].
  intro st. unfold region_labels. rewrite address_residue by assumption. exact B.
Qed.

Lemma save_region lbl regions r e v :
  r < length regions ->
  label_expr lbl e = Public ->
  sec_le (label_expr lbl v) (nth r regions Secret) = true ->
  MCTTyped lbl (region_labels regions) Public (MSStore (address regions r e) v).
Proof.
  intros H A B. constructor; [apply public_address; exact A|].
  intro st. unfold region_labels. rewrite address_residue by assumption.
  destruct (label_expr lbl v); exact B.
Qed.

(* Independent controls. *)

Definition zeros : Mem := fun _ => 0.
Definition blank : Frame := fun _ _ => 0.
Definition changed := put blank Secret 0 1.
Definition clear : MemLabelEnv := fun _ => Public.

Example loop_trace :
  snd (run (Loop [Lit 1] (Load Secret 2 [Lit 7])) blank zeros) =
    [Ops [Lit 1]; Again true; Ops [Lit 7]; Source (MEvLoadAddr 7);
     Write Secret 2; Again false].
Proof. reflexivity. Qed.

Theorem secret_loop_refused : ~ Typed clear (Loop [Fetch Secret 0] Idle).
Proof.
  intro HT. destruct (typed_secure _ _ HT blank zeros changed zeros
    (fun _ => eq_refl) (fun _ _ => eq_refl)) as (_ & _ & E). discriminate.
Qed.

Theorem secret_address_refused : ~ Typed clear (Load Secret 1 [Fetch Secret 0]).
Proof.
  intro HT. destruct (typed_secure _ _ HT blank zeros changed zeros
    (fun _ => eq_refl) (fun _ _ => eq_refl)) as (_ & _ & E). discriminate.
Qed.

Theorem crossed_bank_refused : ~ Typed clear (SetSlot Public 1 [Fetch Secret 0]).
Proof.
  intro HT. destruct (typed_secure _ _ HT blank zeros changed zeros
    (fun _ => eq_refl) (fun _ _ => eq_refl)) as (E & _). specialize (E 1). discriminate.
Qed.

Theorem missing_loop_exit_refused :
  ~ realizes (structured Idle) (Loop [Lit 0] Idle).
Proof.
  intro H. destruct (H blank zeros) as [_ E].
  specialize (E (Some (run Idle blank zeros)) eq_refl). cbn in E. discriminate.
Qed.

Theorem possible_fault_refused s :
  ~ realizes (fun f m r => structured s f m r \/ r = None) s.
Proof.
  intro H. destruct (H blank zeros) as [_ E]. exact (E None (or_intror eq_refl)).
Qed.

Theorem absent_outcomes_refused s : ~ realizes (fun _ _ _ => False) s.
Proof. intro H. destruct (H blank zeros) as [[r E] _]. exact E. Qed.

End IfcLowering.
