(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Bool.Bool Lists.List NArith.NArith Lia.
Require Import packet_steps packet_execution packet_guard_words.
Import ListNotations.

(* Relate the [guard decision](packet_guard_words.v#guard_decision) to
   [fetch and execute](packet_steps.v#execute). Check branch encodings and
   targets even on paths that none of the sample packets take. *)
Module PacketGuardExecution.
Import PacketSteps PacketGuardWords.
Module E := C.E.
Local Open Scope N_scope.

(* The guard branches before consulting any field hidden by these projections.
   In particular no decoding of untagged bits as a capability is necessary. *)
Definition project_input v :=
  match v with
  | C.Scalar _ => Some (E.mkCapArg 0 0 0 0 0 0)
  | C.Sentry _ | C.Link _ => Some (E.mkCapArg 1 1 0 0 0 0)
  | _ => C.project v
  end.

Definition supplied s args :=
  bank s 0 = C.Scalar 0 /\
  forall a, let v := bank s (argno a) in
            project_input v = Some (argument a args) /\ valid v = true.

Definition readable cap f :=
  match f with
  | Tag => True
  | Sealed => E.arg_tag cap <> 0
  | _ => E.arg_tag cap <> 0 /\ E.arg_sealed cap = 0
  end.

Definition permitted args op :=
  match op with
  | Inspect a f _ => readable (argument a args) f
  | _ => True
  end.

Definition tracks s r (live : list Register) :=
  forall d, In d live -> bank s (regno d) = C.Scalar (PacketGuardWords.fetch d r).

Definition available (live : list Register) d :=
  existsb (fun x => regno x =? regno d) live.

Lemma known s r live d : tracks s r live -> available live d = true ->
  bank s (regno d) = C.Scalar (PacketGuardWords.fetch d r).
Proof.
  intros ok read. apply existsb_exists in read as [x [member eq]].
  assert (x = d) by (destruct x,d; discriminate || reflexivity). now apply ok; subst.
Qed.

Definition safe live op :=
  match op with
  | Inspect _ _ _ => true
  | Literal n => existsb (N.eqb n) [2;6;40;56;136]
  | Advance n => available live T1 && existsb (N.eqb n) [40;56;136]
  | LowBits => available live T1
  | BranchZero | BranchNonzero => available live T0
  | BranchDifferent d => available live T0 && available live d
  | BranchBelow => available live T1 && available live T3
  end.

Inductive Action := SetReg (d : Register) (v : N) | Continue (passed : bool).

Definition action op args r :=
  match op with
  | Inspect a f d => SetReg d (projection f (argument a args))
  | Literal n => SetReg T2 n
  | LowBits => SetReg T0 (t1 r mod 8)
  | Advance n => SetReg T3 ((t1 r + n) mod 2^64)
  | BranchZero => Continue (negb (t0 r =? 0))
  | BranchNonzero => Continue (t0 r =? 0)
  | BranchDifferent d => Continue (t0 r =? PacketGuardWords.fetch d r)
  | BranchBelow => Continue (t3 r <=? t1 r)
  end.

Definition assign s d v :=
  machine (pc s + 4) (replace (bank s) (regno d) (C.Scalar v))
    (memory s) (tags s) (returns s) false.

Definition changes act :=
  match act with
  | SetReg d v => [PacketSteps.Register (regno d) 0 v]
  | Continue _ => []
  end.

Definition target s fail act :=
  match act with
  | SetReg d v => assign s d v
  | Continue passed => PacketSteps.jump s (if passed then pc s + 4 else fail)
  end.

Definition ordinary w :=
  negb (existsb (N.eqb (N.land w 0x707f))
    [0x200f;0x4003;0x2003;0x3003;0x4023;0x23;0x2023;0x3023]).

Definition matches_branch here fail w kind x y :=
  ordinary w &&
  (F.bits w 0 7 =? 0x63) && (F.bits w 12 3 =? kind) &&
  (F.bits w 15 5 =? x) && (F.bits w 20 5 =? y) && (F.branch_pc here w =? fail).

Definition matches_op here fail w op :=
  match op with
  | BranchZero => matches_branch here fail w 0 5 0
  | BranchNonzero => matches_branch here fail w 1 5 0
  | BranchDifferent d => matches_branch here fail w 1 5 (regno d)
  | BranchBelow => matches_branch here fail w 6 6 28
  | _ => w =? encode op 0
  end.

Lemma scalar s d v : v < 2^64 ->
  write s (pc s + 4) (returns s) (regno d) (C.Scalar v) =
  Some (changes (SetReg d v), assign s d v).
Proof.
  intros bound. unfold write. cbn [valid]. rewrite (proj2 (N.ltb_lt _ _) bound).
  destruct d; reflexivity.
Qed.

Lemma inspect s args a f d :
  supplied s args -> readable (argument a args) f ->
  let v := projection f (argument a args) in
  execute s (encode (Inspect a f d) 0) = Some (changes (SetReg d v), assign s d v).
Proof.
  intros [_ supplied_args] read. destruct (supplied_args a) as [input ok].
  assert (decode : execute s (encode (Inspect a f d) 0) =
      write s (pc s + 4) (returns s) (regno d)
        (compute (encode (Inspect a f d) 0) (bank s (argno a))
           (bank s (F.bits (encode (Inspect a f d) 0) 20 5)))).
  { destruct a, f, d; reflexivity. }
  destruct (bank s (argno a)) as [| |lo pos hi perm| | |] eqn:data; try discriminate.
  all: injection input as cap_eq; rewrite <- cap_eq in read |- *.
  1,3,4: rewrite decode; destruct f; cbn [readable E.arg_tag E.arg_sealed] in read;
    first [intuition discriminate |destruct a,d; reflexivity].
  assert (small : projection f (E.mkCapArg 1 0 lo pos (hi-lo) perm) < 2^64).
  { cbn [valid] in ok. rewrite !andb_true_iff, existsb_exists in ok.
    destruct ok as [[[[[[[l h] _] limit] _] _] _] [p [member eq]]].
    apply N.eqb_eq in eq. subst perm. apply N.leb_le in h. apply N.leb_le in l. apply N.leb_le in limit.
    assert (p <= 255) by (cbn in member; intuition lia).
    destruct f; cbn [projection E.arg_base E.arg_tag E.arg_sealed E.arg_addr E.arg_len E.arg_perm]; lia. }
  cbv zeta.
  transitivity (write s (pc s + 4) (returns s) (regno d)
    (C.Scalar (projection f (E.mkCapArg 1 0 lo pos (hi-lo) perm)))).
  - rewrite decode. destruct a, f, d; reflexivity.
  - now apply scalar.
Qed.

Lemma branch s fail w kind x y u v :
  matches_branch (pc s) fail w kind x y = true ->
  bank s x = C.Scalar u -> bank s y = C.Scalar v ->
  let proceed := if kind =? 0 then negb (u =? v)
                 else if kind =? 1 then u =? v else v <=? u in
  kind = 0 \/ kind = 1 \/ kind = 6 ->
  execute s w = Some ([], target s fail (Continue proceed)).
Proof.
  unfold matches_branch, ordinary. rewrite !andb_true_iff, negb_true_iff, !N.eqb_eq.
  intros [[[[[other op] mode] left] right] to] l r.
  unfold execute. cbv zeta.
  rewrite other, op, left, right, l, r. cbn [PacketSteps.branch].
  rewrite mode, to. intros [->|[->| ->]].
  - destruct (u =? v); reflexivity.
  - destruct (u =? v); reflexivity.
  - destruct (N.ltb_spec u v), (N.leb_spec v u); reflexivity || lia.
Qed.

Ltac decode_write :=
  match goal with |- execute ?s ?w = ?rhs =>
    change (write s (pc s + 4) (returns s) (F.bits w 7 5)
      (compute w (bank s (F.bits w 15 5)) (bank s (F.bits w 20 5))) = rhs)
  end.

Theorem instruction s fail args r live op w :
  supplied s args -> tracks s r live -> permitted args op -> safe live op = true ->
  matches_op (pc s) fail w op = true ->
  let act := action op args r in
  execute s w = Some (changes act, target s fail act).
Proof.
  intros supplied_args tracked allowed. pose proof (proj1 supplied_args) as zero.
  destruct op as [a f d|n| |n| | |d|]; cbn [matches_op safe action]; intros ready word.
  - apply N.eqb_eq in word. subst w. apply inspect; assumption.
  - apply N.eqb_eq in word. subst w. apply existsb_exists in ready as [v [member eq]].
    apply N.eqb_eq in eq. subst n. cbn in member.
    destruct member as [<- | [<- | [<- | [<- | [<- | []]]]]];
      decode_write; change (F.bits _ 15 5) with 0; rewrite zero; reflexivity.
  - apply N.eqb_eq in word. subst w.
    decode_write. change (F.bits _ 15 5) with 6.
    change (available live T1 = true) in ready.
    pose proof (known s r live T1 tracked ready) as base. change (bank s 6 = C.Scalar (t1 r)) in base.
    rewrite base. change (compute _ _ _) with (C.Scalar (N.land (t1 r) (N.ones 3))).
    rewrite N.land_ones. apply (scalar s T0 (t1 r mod 8)).
    pose proof (N.mod_lt (t1 r) 8 ltac:(discriminate)). lia.
  - apply N.eqb_eq in word. subst w. apply andb_true_iff in ready as [read size].
    pose proof (known s r live T1 tracked read) as base.
    change (bank s 6 = C.Scalar (t1 r)) in base.
    apply existsb_exists in size as [v [member eq]]. apply N.eqb_eq in eq. subst n.
    cbn in member. destruct member as [<- | [<- | [<- | []]]];
      decode_write; change (F.bits _ 15 5) with 6;
      rewrite base;
      match goal with |- _ = Some (changes (SetReg T3 ?value), _) => apply (scalar s T3 value) end;
      apply N.mod_lt; discriminate.
  - exact (branch s fail w 0 5 0 (t0 r) 0 word (known _ _ _ _ tracked ready) zero (or_introl eq_refl)).
  - exact (branch s fail w 1 5 0 (t0 r) 0 word (known _ _ _ _ tracked ready) zero (or_intror (or_introl eq_refl))).
  - apply andb_true_iff in ready as [l h].
    exact (branch s fail w 1 5 (regno d) (t0 r) (PacketGuardWords.fetch d r)
      word (known _ _ _ _ tracked l) (known _ _ _ _ tracked h) (or_intror (or_introl eq_refl))).
  - apply andb_true_iff in ready as [l h].
    exact (branch s fail w 6 6 28 (t1 r) (t3 r)
      word (known _ _ _ _ tracked l) (known _ _ _ _ tracked h) (or_intror (or_intror eq_refl))).
Qed.

Definition next_live live op :=
  match op with
  | Inspect _ _ d => d :: live
  | Literal _ => T2 :: live
  | Advance _ => T3 :: live
  | LowBits => T0 :: live
  | _ => live
  end.

Definition update r act :=
  match act with
  | SetReg d v => put d v r
  | Continue _ => r
  end.

Definition passed act :=
  match act with
  | SetReg _ _ => true
  | Continue b => b
  end.

Fixpoint legal ops args r :=
  match ops with
  | [] => True
  | op :: rest => permitted args op /\
      (passed (action op args r) = true -> legal rest args (update r (action op args r)))
  end.

Lemma block_legal a size mask previous rest args :
  (forall r, legal rest args r) -> forall r, legal (block a size mask previous ++ rest) args r.
Proof.
  intros tail r. destruct previous;
    cbn [block app legal action passed permitted readable update put t0 t1 t2 t3 projection];
    repeat match goal with
    | |- legal rest _ _ => apply tail
    | |- _ /\ _ => split
    | |- True => exact I
    | |- _ = true -> _ => intro
    | |- _ <> 0 => apply N.eqb_neq; now apply negb_true_iff
    | |- _ = 0 => now apply N.eqb_eq
    end.
Qed.

Theorem program_legal args r : legal program args r.
Proof.
  revert r. unfold program. repeat apply block_legal.
  rewrite <- (app_nil_r (block Packet 40 2 true)). apply block_legal. exact (fun _ => I).
Qed.

Lemma decision op ops args r :
  let act := action op args r in
  PacketGuardWords.run (op :: ops) args r =
  passed act && PacketGuardWords.run ops args (update r act).
Proof. destruct op; reflexivity. Qed.

Definition fixed i original s :=
  memory s = memory original /\ tags s = tags original /\
  bank s 1 = C.Link (F.resume i) /\
  stopped s = false /\
  forall q, q <> 5 -> q <> 6 -> q <> 7 -> q <> 28 -> q <> 10 ->
    bank s q = bank original q.

Definition preserved i original s :=
  fixed i original s /\ bank s 10 = bank original 10 /\ returns s = returns original.

Lemma preserve i original s fail act : preserved i original s ->
  preserved i original (target s fail act).
Proof.
  intros [[mem [caps [link [active untouched]]]] [arena continuations]].
  destruct act as [d v |ok].
  - split.
    + unfold fixed. cbn [target assign bank memory tags stopped]. unfold replace.
      split; [exact mem|]. split; [exact caps|]. split; [destruct d; exact link|].
      split; [reflexivity|]. intros q a b c e f.
      destruct (N.eqb_spec q (regno d)) as [-> |]; [destruct d; contradiction |auto].
    + split; [destruct d; exact arena |exact continuations].
  - unfold preserved, fixed. cbn [target PacketSteps.jump]. auto 10.
Qed.

Lemma retained i s t args :
  supplied s args -> preserved i s t -> supplied t args.
Proof.
  intros [zero input] [[_ [_ [_ [_ same]]]] [arena _]].
  split; [rewrite same by discriminate; exact zero |].
  intro a. cbv zeta. specialize (input a). destruct a; cbn [argno];
    first [rewrite arena |rewrite same by discriminate]; exact input.
Qed.

Lemma remember_write s r live d v :
  tracks s r live -> tracks (assign s d v) (put d v r) (d :: live).
Proof.
  intros available x member. cbn [assign bank]. unfold replace.
  destruct (N.eqb_spec (regno x) (regno d)) as [same|different].
  - assert (x = d) by (destruct x,d; discriminate || reflexivity).
    subst x. destruct d; reflexivity.
  - destruct member as [-> |inside]; [contradiction |].
    rewrite (available x inside). destruct x,d; contradiction || reflexivity.
Qed.

Lemma remember_step s r live args op fail :
  tracks s r live ->
  let act := action op args r in
  tracks (target s fail act) (update r act) (next_live live op).
Proof. intros current. destruct op; first [exact current |apply remember_write; exact current]. Qed.

Definition local_pc i loc := (F.guard i <=? loc) && (loc <? F.body i).
Definition refusal i := F.guard i + jump_offset + 4.

Definition matches_jump here raw w :=
  ordinary w && (F.bits w 0 7 =? 0x6f) && (F.bits w 7 5 =? 0) && (F.jump_pc here w =? raw).

Fixpoint checked i here live ops :=
  local_pc i here &&
  match PacketSteps.fetch (F.linked i) here with
  | None => false
  | Some w =>
      match ops with
      | [] => matches_jump here (F.raw i) w
      | op :: rest =>
          safe live op && matches_op here (refusal i) w op &&
          checked i (here + 4) (next_live live op) rest
      end
  end.

Definition check i :=
  checked i (F.guard i) [] program &&
  local_pc i (refusal i) && local_pc i (refusal i + 4) &&
  negb (local_pc i (F.resume i)) && negb (local_pc i (F.raw i)) &&
  match PacketSteps.fetch (F.linked i) (refusal i), PacketSteps.fetch (F.linked i) (refusal i + 4) with
  | Some set_status, Some ret => (set_status =? 0x0010051b) && (ret =? 0x8067)
  | _, _ => false
  end.

Inductive Path i original : Machine -> list Sample -> Machine -> Prop :=
| Done s : Path i original s [] s
| Step s w es t rest final :
    local_pc i (pc s) = true ->
    fixed i original s ->
    PacketSteps.fetch (F.linked i) (pc s) = Some w ->
    execute s w = Some (es, t) ->
    flat_map PacketExecution.access es = [] ->
    Path i original t rest final ->
    Path i original s (retired (pc s) w es :: rest) final.

Definition end_at i success := if success : bool then F.raw i else refusal i.

(* [Guard predicates](packet_entry_exclusion.v#guard_arg_ok) in execution
   order. Later entries describe hypothetical tests, never reads of
   hidden fields on the refusal path. *)
Definition predicates c n p :=
  [true; negb (E.arg_tag c =? 0); true; E.arg_sealed c =? 0;
   true; true; E.arg_addr c =? E.arg_base c; true; E.arg_base c mod 8 =? 0;
   true; true; E.arg_len c =? n; true; true; E.arg_perm c =? p].

Definition checks args :=
  let a := E.ea_arena args in let b := E.ea_result args in
  let c := E.ea_dst args in let d := E.ea_pkt args in
  predicates a 136 6 ++ [true] ++
  predicates b 56 6 ++ [E.arg_base a + 136 <=? E.arg_base b; true] ++
  predicates c 40 6 ++ [E.arg_base b + 56 <=? E.arg_base c; true] ++
  predicates d 40 2 ++ [E.arg_base c + 40 <=? E.arg_base d; true].

Fixpoint tests ops args r :=
  match ops with
  | [] => []
  | op :: rest =>
    let act := action op args r in
    passed act :: tests rest args (update r act)
  end.

Lemma project_tests args r : B.call_address_bounded args ->
  tests program args r = checks args.
Proof.
  intros [ha [hb [hc hd]]].
  unfold program, block, checks, predicates.
  cbn [tests app action passed update put projection argument t0 t1 t2 t3 PacketGuardWords.fetch].
  rewrite (end_exact _ 136 ha), (end_exact _ 56 hb), (end_exact _ 40 hc) by lia.
  reflexivity.
Qed.

Fixpoint first (flags : list bool) : option nat :=
  match flags with
  | [] => None
  | false :: _ => Some O
  | true :: tail => option_map S (first tail)
  end.

Fixpoint line here n :=
  match n with
  | O => [here]
  | S k => here :: line (here + 4) k
  end.

Definition stopping ops args r :=
  match first (tests ops args r) with Some k => k | None => length ops end.

Lemma accepts ops args r :
  PacketGuardWords.run ops args r = true <-> first (tests ops args r) = None.
Proof.
  revert r. induction ops as [|op ops ih]; intro r; [easy|].
  rewrite decision. cbn [tests first]. destruct (passed _); [|easy].
  rewrite Bool.andb_true_l, ih. destruct (first _); easy.
Qed.

Definition observed i failure :=
  match failure with
  | None => line (F.guard i) (length program)
  | Some k => line (F.guard i) k ++ [refusal i; refusal i + 4]
  end.

Definition disclosed args := first (checks args).

Lemma extent here k :
  length (line here k) = S k /\ last (line here k) 0 = here + 4 * N.of_nat k.
Proof.
  revert here. induction k as [|k ih]; intro here; [cbn; lia|].
  destruct (ih (here + 4)) as [len final].
  cbn [line length]. rewrite len, Nat2N.inj_succ. split; [reflexivity|].
  cbn [last]. destruct (line (here + 4) k); [discriminate|]. lia.
Qed.

(* Recover the first failed word from a PC trace alone. A failure at
   the last conditional costs as many retirements as success. *)
Definition identify i (pcs : list N) :=
  if last pcs 0 =? refusal i + 4 then Some (length pcs - 3)%nat else None.

Theorem recover_site i failure : identify i (observed i failure) = failure.
Proof.
  unfold identify. destruct failure as [k|]; cbn [observed].
  - rewrite length_app, (proj1 (extent _ _)).
    replace (last (line (F.guard i) k ++ [refusal i; refusal i + 4]) 0)
      with (refusal i + 4).
    + rewrite N.eqb_refl. f_equal. cbn [length]. lia.
    + generalize (line (F.guard i) k). induction l; [reflexivity|].
      destruct l; [reflexivity|exact IHl].
  - rewrite (proj2 (extent _ _)). unfold refusal, jump_offset.
    destruct (_ =? _) eqn:eq; [apply N.eqb_eq in eq; lia|reflexivity].
Qed.

Theorem sequence i original args ops :
  supplied original args ->
  forall s r live,
  tracks s r live -> preserved i original s -> legal ops args r ->
  checked i (pc s) live ops = true ->
  exists rows last,
    Path i original s rows last /\ preserved i original last /\
    pc last = end_at i (PacketGuardWords.run ops args r) /\
    (length rows <= S (length ops))%nat /\
    map location rows = line (pc s) (stopping ops args r).
Proof.
  intros supplied_args. induction ops as [|op rest ih]; intros s r live available_regs fixed_regs legal_ops ok;
    cbn [checked] in ok; apply andb_true_iff in ok as [loc fetched];
    destruct (PacketSteps.fetch _ _) as [w|] eqn:word; [|discriminate| |discriminate].
  - unfold matches_jump, ordinary in fetched. rewrite !andb_true_iff, negb_true_iff, !N.eqb_eq in fetched.
    destruct fetched as [[[other is_jump] no_link] destination].
    exists [retired (pc s) w []], (PacketSteps.jump s (F.raw i)).
    split.
    + econstructor; [exact loc|exact (proj1 fixed_regs)|exact word| |reflexivity|constructor].
      unfold execute. cbv zeta. rewrite other, is_jump, no_link, destination. reflexivity.
    + split; [exact (preserve _ _ _ (F.raw i) (Continue false) fixed_regs) |].
      split; [reflexivity|]. split; reflexivity.
  - rewrite !andb_true_iff in fetched. destruct fetched as [[ready form] tail].
    cbn [legal] in legal_ops. destruct legal_ops as [allowed later].
    pose proof (instruction s (refusal i) args r live op w
      (retained _ _ _ _ supplied_args fixed_regs) available_regs allowed ready form) as executed.
    rewrite decision. set (act := action op args r) in *.
    set (t := target s (refusal i) act).
    pose proof (preserve _ _ _ (refusal i) act fixed_regs) as kept.
    assert (no_access : flat_map PacketExecution.access (changes act) = []) by (destruct act; reflexivity).
    assert (next : pc t = if passed act then pc s + 4 else refusal i).
    { unfold t. destruct act; reflexivity. }
    destruct (passed act) eqn:taken.
    + rewrite <- next in tail.
      destruct (ih t _ _ (remember_step s r live args op (refusal i) available_regs) kept (later eq_refl) tail)
        as [rows [last [path [held [arrived [count itinerary]]]]]].
      exists (retired (pc s) w (changes act) :: rows), last.
      split; [econstructor; [exact loc|exact (proj1 fixed_regs)|exact word|exact executed|exact no_access|exact path]|].
      split; [exact held|]. split; [exact arrived|]. split; [cbn [length]; lia|].
      cbn [map location]. rewrite itinerary, next. unfold stopping. cbn [tests length].
      fold act. rewrite taken. cbn [first]. destruct (first _); reflexivity.
    + exists [retired (pc s) w (changes act)], t.
      split; [econstructor; [exact loc|exact (proj1 fixed_regs)|exact word|exact executed|exact no_access|constructor]|].
      split; [exact kept|]. split; [exact next|]. split; [cbn [length]; lia|].
      unfold stopping. cbn [tests]. fold act. rewrite taken. reflexivity.
Qed.

Lemma join i original s rows t rest u :
  Path i original s rows t -> Path i original t rest u -> Path i original s (rows ++ rest) u.
Proof. intros path later. induction path; [exact later |cbn [app]; econstructor; eauto]. Qed.

Lemma trace i original s rows t :
  Path i original s rows t ->
  Steps (F.linked i) s rows t /\ PacketExecution.transfers rows = [].
Proof.
  intros path. induction path as [s|s w es t rest final loc kept word step quiet tail [steps reads]].
  - split; [constructor|reflexivity].
  - split.
    + destruct kept as [_ [_ [_ [active _]]]]. econstructor; eauto.
    + unfold PacketExecution.transfers in *. cbn [flat_map effects]. now rewrite quiet, reads.
Qed.

Lemma checked_image i : check i = true ->
  checked i (F.guard i) [] program = true /\
  local_pc i (refusal i) = true /\ local_pc i (refusal i + 4) = true /\
  local_pc i (F.resume i) = false /\ local_pc i (F.raw i) = false /\
  PacketSteps.fetch (F.linked i) (refusal i) = Some 0x0010051b /\
  PacketSteps.fetch (F.linked i) (refusal i + 4) = Some 0x8067.
Proof.
  unfold check. rewrite !andb_true_iff, !negb_true_iff.
  intros [[[[[body a] b] c] d] words].
  destruct (PacketSteps.fetch _ _) as [w|], (PacketSteps.fetch _ _) as [ret|]; try discriminate.
  rewrite andb_true_iff, !N.eqb_eq in words. destruct words as [-> ->]. auto 10.
Qed.

Lemma reject i original s caller :
  check i = true -> bank original 0 = C.Scalar 0 ->
  returns original = F.resume i :: caller ->
  preserved i original s -> pc s = refusal i ->
  exists rows last,
    Path i original s rows last /\ length rows = 2%nat /\
    map location rows = [refusal i; refusal i + 4] /\ fixed i original last /\
    pc last = F.resume i /\ returns last = caller /\ bank last 10 = C.Scalar 1.
Proof.
  intros ok zero stack [[mem [caps [link [active same]]]] [arena returns_same]] here.
  destruct (checked_image _ ok) as [_ [a [b [_ [_ [set_status ret]]]]]].
  set (write_status := replace (bank s) 10 (C.Scalar 1)).
  set (next := machine (pc s + 4) write_status (memory s) (tags s) (returns s) false).
  assert (switched : forall loc rs,
      fixed i original (machine loc write_status (memory s) (tags s) rs false)).
  { intros loc rs. unfold fixed. cbn [memory tags bank stopped]. unfold write_status, replace.
    split; [exact mem|]. split; [exact caps|]. split; [exact link|].
    split; [reflexivity|]. intros q l h m n away. rewrite (proj2 (N.eqb_neq _ _) away). auto. }
  exists [retired (pc s) 0x0010051b [PacketSteps.Register 10 0 1]; retired (pc next) 0x8067 []],
    (machine (F.resume i) write_status (memory s) (tags s) caller false).
  split; [|split; [reflexivity|]; split; [cbn [map location]; unfold next; cbn [pc]; now rewrite here|]; split; [apply switched|repeat split]].
  econstructor.
  - now rewrite here.
  - unfold fixed. auto 10.
  - now rewrite here.
  - decode_write. change (F.bits _ 15 5) with 0. rewrite same by discriminate. rewrite zero. reflexivity.
  - reflexivity.
  - econstructor.
    + cbn [next pc]. now rewrite here.
    + apply switched.
    + cbn [next pc]. now rewrite here.
    + match goal with |- _ = ?rhs => change (match bank s 1, returns s with
       | C.Link target, ret :: tail =>
           if target =? ret then Some (([] : list Effect), machine target write_status (memory s) (tags s) tail false)
           else None
       | _, _ => None end = rhs) end.
      rewrite link, returns_same, stack, N.eqb_refl. reflexivity.
    + reflexivity.
    + constructor.
Qed.

Lemma bounded s args : supplied s args -> B.call_address_bounded args.
Proof.
  intros [_ inputs].
  assert (every : forall a, B.address_bounded (argument a args)).
  { intro a. destruct (inputs a) as [projected cap].
    destruct (bank s (argno a)) as [| |lo pos hi perm| | |]; try discriminate.
    all: injection projected as <-.
    1,3,4: vm_compute; discriminate.
    unfold B.address_bounded. cbn [E.arg_base E.arg_len].
    cbn [valid] in cap. rewrite !andb_true_iff, !N.ltb_lt, !N.leb_le in cap. lia. }
  exact (conj (every Arena) (conj (every Result) (conj (every Destination) (every Packet)))).
Qed.

Definition starts i s args caller :=
  pc s = F.guard i /\ stopped s = false /\ supplied s args /\
  bank s 1 = C.Link (F.resume i) /\ returns s = F.resume i :: caller.

Definition result i s args caller last :=
  fixed i s last /\
  match E.run_entry_guard args with
  | E.ReachRaw =>
      pc last = F.raw i /\ preserved i s last /\ supplied last args
  | E.ExitRefuse code =>
      code = 1 /\ pc last = F.resume i /\ returns last = caller /\ bank last 10 = C.Scalar 1
  end.

Theorem schedule i s args caller :
  check i = true -> starts i s args caller ->
  exists rows last,
    Path i s s rows last /\ (length rows <= 70)%nat /\
    map location rows = observed i (disclosed args) /\ result i s args caller last.
Proof.
  intros ok [here [active [grants [link stack]]]].
  pose proof (proj1 (checked_image _ ok)) as code. rewrite <- here in code.
  assert (initial : preserved i s s) by (unfold preserved, fixed; auto 10).
  set (r := regs 0 0 0 0).
  destruct (sequence i s args program grants s r [] ltac:(intros d member; contradiction) initial
    (program_legal args r) code)
    as [rows [t [path [kept [at_end [count itinerary]]]]]].
  unfold stopping in itinerary. rewrite here, (project_tests _ _ (bounded _ _ grants)) in itinerary.
  pose proof (accepts program args r) as success.
  rewrite (project_tests _ _ (bounded _ _ grants)) in success. unfold disclosed.
  change (length rows <= 68)%nat in count.
  unfold result. rewrite <- (guard_decision args r (bounded _ _ grants)).
  destruct (PacketGuardWords.run program args r).
  - rewrite (proj1 success eq_refl) in *.
    exists rows, t. split; [exact path|]. split; [lia|]. split; [exact itinerary|]. split; [exact (proj1 kept)|].
    split; [exact at_end|]. split; [exact kept|]. exact (retained _ _ _ _ grants kept).
  - destruct (reject i s t caller ok (proj1 grants) stack kept at_end)
      as [rest [last [failed [cost [reply [preserve_regs status]]]]]].
    destruct (first (checks args)) as [k|]; [|intuition discriminate].
    exists (rows ++ rest), last. split; [eapply join; eassumption|].
    split; [rewrite length_app; lia|]. split; [now rewrite map_app, itinerary, reply|].
    split; [exact preserve_regs|]. auto.
Qed.

Theorem guard i s args caller :
  check i = true -> starts i s args caller ->
  exists rows last,
    Path i s s rows last /\ (length rows <= 70)%nat /\ result i s args caller last.
Proof.
  intros ok init. destruct (schedule _ _ _ _ ok init) as [rows [last [path [bound [_ verdict]]]]].
  exists rows, last. auto.
Qed.

(* On success the abbreviated observations recover all four original data
   arguments, exactly as in the [execution report](packet_execution.v#inputs). *)
Theorem raw_inputs s args :
  supplied s args -> E.run_entry_guard args = E.ReachRaw ->
  PacketExecution.inputs s = Some args.
Proof.
  intros [_ source]. unfold E.run_entry_guard. destruct (_ && _) eqn:accepted; [|discriminate].
  intros _. rewrite !andb_true_iff in accepted.
  destruct accepted as [[[[arena result] dst] pkt] _].
  assert (actual : forall a n p, E.guard_arg_ok n p (argument a args) = true ->
      C.project (bank s (argno a)) = Some (argument a args)).
  { intros a n p ok. destruct (source a) as [projected valid_arg].
    destruct (bank s (argno a)); try discriminate; try exact projected;
      injection projected as same; rewrite <- same in ok; discriminate. }
  pose proof (actual Arena _ _ arena) as ar. pose proof (actual Result _ _ result) as res.
  pose proof (actual Destination _ _ dst) as dest. pose proof (actual Packet _ _ pkt) as packet.
  cbn [argno argument] in ar, res, dest, packet.
  unfold PacketExecution.inputs. rewrite ar, res, dest, packet. destruct args; reflexivity.
Qed.

Lemma failed flags k :
  first flags = Some k -> nth_error flags k = Some false.
Proof.
  revert k. induction flags as [|b flags ih]; intros k; [discriminate|].
  destruct b; cbn [first].
  - destruct (first flags) eqn:f; [|discriminate]. injection 1 as <-. now apply ih.
  - injection 1 as <-. reflexivity.
Qed.

Theorem budget i args : (length (observed i (disclosed args)) <= 68)%nat.
Proof.
  unfold disclosed. destruct (first (checks args)) as [k|] eqn:choice.
  - pose proof (failed _ _ choice) as miss.
    assert (in_range : (k < 67)%nat).
    { change (k < length (checks args))%nat. apply nth_error_Some. congruence. }
    assert (earlier : k <> 66%nat) by (intros ->; discriminate).
    cbn [observed]. rewrite length_app, (proj1 (extent _ _)). cbn [length]. lia.
  - reflexivity.
Qed.

Definition complete i s rows t :=
  Steps (F.linked i) s rows t /\
  Forall (fun row => local_pc i (location row) = true) rows /\
  local_pc i (pc t) = false.

Lemma unambiguous i original s rows t : Path i original s rows t ->
  local_pc i (pc t) = false ->
  forall other u, complete i s other u -> rows = other /\ t = u.
Proof.
  induction 1 as [s|s w es t rest final active saved fetch_at ran quiet tail ih];
    intros done other u [rival [local outside]];
    inversion rival as [|a x changes b more z live fetched executed after]; subst.
  - easy.
  - inversion local; subst. cbn [location] in *. congruence.
  - congruence.
  - rewrite fetch_at in fetched. injection fetched as <-. rewrite ran in executed.
    injection executed as <- <-. inversion local; subst.
    destruct (ih done more u ltac:(unfold complete; auto)) as [-> ->]. auto.
Qed.

Theorem finished i s args caller rows t :
  check i = true -> starts i s args caller -> complete i s rows t ->
  map location rows = observed i (disclosed args) /\
  PacketExecution.transfers rows = [] /\ result i s args caller t.
Proof.
  intros ok start run.
  destruct (schedule _ _ _ _ ok start) as [history [last [path [_ [shape outcome]]]]].
  assert (done : local_pc i (pc last) = false).
  { destruct (checked_image _ ok) as [_ [_ [_ [left [right _]]]]].
    destruct outcome as [_ verdict]. destruct (E.run_entry_guard args) in verdict.
    - now rewrite (proj1 verdict).
    - now rewrite (proj1 (proj2 verdict)). }
  destruct (unambiguous _ _ _ _ _ path done _ _ run) as [<- <-].
  split; [exact shape|]. split; [exact (proj2 (trace _ _ _ _ _ path))|exact outcome].
Qed.

(* Control-flow observation excludes register values. Distinct bases may
   be visible in the register write effects even on two accepting runs. *)
Theorem disclosure i s a caller rows t s' a' caller' rows' t' :
  check i = true ->
  starts i s a caller -> complete i s rows t ->
  starts i s' a' caller' -> complete i s' rows' t' ->
  (map location rows = map location rows' <-> disclosed a = disclosed a').
Proof.
  intros ok left run right other.
  rewrite (proj1 (finished _ _ _ _ _ _ ok left run)), (proj1 (finished _ _ _ _ _ _ ok right other)).
  split; [|now intros ->]. intro same. apply (f_equal (identify i)) in same.
  now rewrite !recover_site in same.
Qed.

Definition overlap :=
  let a := E.valid_entry_args 0 in
  E.mkEntryArgs (E.ea_arena a) (E.ea_result a) (E.ea_dst a)
    (E.mkCapArg 1 0 224 224 40 2).

Example equal_lengths i :
  disclosed (E.valid_entry_args 0) = None /\
  disclosed overlap = Some 65%nat /\
  length (observed i None) = length (observed i (Some 65%nat)) /\
  observed i None <> observed i (Some 65%nat).
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  intro same. apply (f_equal (identify i)) in same.
  rewrite !recover_site in same. discriminate.
Qed.

Example first_fault :
  let a := E.valid_entry_args 0 in
  let invalid := E.mkCapArg 0 1 1 2 3 4 in
  disclosed (E.mkEntryArgs invalid (E.ea_result a) (E.ea_dst a) invalid) = Some 1%nat.
Proof. reflexivity. Qed.

End PacketGuardExecution.
