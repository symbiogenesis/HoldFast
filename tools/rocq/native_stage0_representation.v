(* SPDX-License-Identifier: Apache-2.0 *)
(* Validate [schema 2 signatures](native_stage0_projection.v#contract)
   before packing the arguments of the [four routes](native_stage0_route.v#coverage).
   Preserve descriptor permissions as data. Protect every input span by
   address, even if a different register holds a writable alias. *)
From Stdlib Require Import Strings.String Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
Require Import native_stage0_ir native_stage0_projection native_stage0_export native_stage0_erasure
  native_stage0_trace native_stage0_authority native_stage0_guard native_stage0_entry
  native_stage0_pipeline native_stage0_delivery native_stage0_layout native_stage0_bank
  native_stage0_machine native_stage0_realization native_stage0_route.
Import NativeStage0IR StageProjection StageTrace StageAuthority StageEntry ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Module StageRepresentation.

Inductive argument :=
| Word (n : N)
| Header (generation produced consumed : N)
| Buffer (cap : CapVal).

Definition bound t : N :=
  match t with
  | "u8" => 256 | "u32" => 4294967296 | "usize" => 18446744073709551616
  | "SlotState" => 6 | _ => 0
  end.

(* A well-formed descriptor need not be usable for a particular operation.
   Submit and Take inspect the permissions before accessing the spans. *)
Definition fits origin p arg : Prop :=
  match arg with
  | Word n => (n < bound (category p))%N
  | Header g x y => category p = "RingHeader" /\
      (g < 2^32 /\ x < 2^32 /\ y < 2^32)%N
  | Buffer c =>
      category p = "Span" /\ (passing p = "in" \/ passing p = "ref") /\
      cap_tag c = true /\ cap_addr c = cap_base c /\
      (address origin (cap_base c) < 2^36 /\
       address origin (cap_base c + cap_length c) <= 2^36)%N
  end.

Definition valid origin p arg :=
  match arg with
  | Word n => (n <? bound (category p))%N
  | Header g x y => String.eqb (category p) "RingHeader" &&
      (g <? 2^32)%N && (x <? 2^32)%N && (y <? 2^32)%N
  | Buffer c =>
      String.eqb (category p) "Span" &&
      (String.eqb (passing p) "in" || String.eqb (passing p) "ref") &&
      cap_tag c && Nat.eqb (cap_addr c) (cap_base c) &&
      in_range (address origin (cap_base c)) &&
      (address origin (cap_base c + cap_length c) <=? 2^36)%N
  end.

Fixpoint check origin params args :=
  match params,args with
  | [],[] => true
  | p :: ps, a :: rest => valid origin p a && check origin ps rest
  | _,_ => false
  end.

Lemma accepted origin p arg : valid origin p arg = true <-> fits origin p arg.
Proof.
  destruct arg; cbn [valid fits]; unfold in_range;
    rewrite ?andb_true_iff, ?orb_true_iff, ?String.eqb_eq, ?Nat.eqb_eq, ?N.ltb_lt, ?N.leb_le; tauto.
Qed.

Theorem exact origin params args :
  check origin params args = true <-> Forall2 (fits origin) params args.
Proof.
  revert args. induction params as [|p ps IH]; intros [|a args]; cbn [check].
  - split; constructor.
  - split; [discriminate|inversion 1].
  - split; [discriminate|inversion 1].
  - rewrite andb_true_iff, accepted, IH.
    split; [intros [head tail]; now constructor|inversion 1; auto].
Qed.

Definition cells arg :=
  match arg with
  | Word n => [VInt n]
  | Header g x y => [VInt g; VInt x; VInt y]
  | Buffer c => [VCap c]
  end.

Definition registers := flat_map cells.

(* Compare the two independent flattenings with source-level bindings.
   The register vector has no names. The projection labels have no values. *)
Definition fields p a :=
  match a with
  | Word n => [(identifier p,VInt n)]
  | Buffer c => [(identifier p,VCap c)]
  | Header g x y =>
      [("ring.Generation",VInt g); ("ring.Produced",VInt x); ("ring.Consumed",VInt y)]
  end.

Definition bindings params args :=
  flat_map (fun '(p,a) => fields p a) (combine params args).

Lemma split_fields origin params args :
  Forall2 (fits origin) params args ->
  map fst (bindings params args) = flat_map labels params /\
  map snd (bindings params args) = registers args.
Proof.
  induction 1 as [|p a ps args fits_head _ [names values]]; [now split|].
  unfold bindings, registers in *. cbn [combine flat_map]. rewrite !map_app, names, values.
  split; [f_equal|now destruct a].
  unfold labels. destruct a as [n|g x y|c]; cbn [fits] in fits_head.
  - destruct (String.eqb (category p) "RingHeader") eqn:E; [|reflexivity].
    apply String.eqb_eq in E. rewrite E in fits_head. cbn [bound] in fits_head. lia.
  - now rewrite (proj1 fits_head).
  - now rewrite (proj1 fits_head).
Qed.

Lemma same xs ys : same_inputs xs ys = true -> xs = ys.
Proof.
  revert ys. induction xs as [|[x m t k] xs IH]; intros [|[y n u l] ys]; try discriminate; try reflexivity.
  cbn [same_inputs identifier passing category kind]. rewrite !andb_true_iff, !String.eqb_eq.
  intros [[[[-> ->] ->] kind_ok] tail]. rewrite (IH _ tail).
  destruct k,l; try discriminate; reflexivity.
Qed.

Lemma position_ok f names base i x :
  numbered f base names = true -> nth_error names i = Some x ->
  register f x = Some (base + i).
Proof.
  revert base i. induction names as [|a names IH]; intros base [|i]; try discriminate;
    cbn [numbered nth_error]; destruct (register f a) as [r|] eqn:R; try discriminate;
    rewrite andb_true_iff, Nat.eqb_eq; intros [<- rest].
  - injection 1 as <-. now rewrite Nat.add_0_r.
  - replace (base + S i) with (S base + i) by lia. now apply IH.
Qed.

Definition aligned f args :=
  let names := flat_map labels (inputs f) in
  List.length names = List.length (registers args) /\
  forall p a x v, In (p,a) (combine (inputs f) args) -> In (x,v) (fields p a) ->
    exists i, register f x = Some i /\ nth_error names i = Some x /\
      nth_error (registers args) i = Some v.

Theorem flattened f capacity code :
  interpret f capacity = Some code ->
  (inputs f, output_type f) = contract (name f) /\
  forall origin args, check origin (inputs f) args = true -> aligned f args.
Proof.
  unfold interpret. destruct (body f); try discriminate.
  destruct (interface f) eqn:ok; [|discriminate]. intros _.
  unfold interface in ok. rewrite !andb_true_iff, String.eqb_eq in ok.
  destruct ok as [[[_ ps] out] numbers]. split.
  - now rewrite <- (same _ _ ps), <- out, <- surjective_pairing.
  - intros origin args accepted_args. apply exact in accepted_args.
    destruct (split_fields _ _ _ accepted_args) as [names values].
    split; [now rewrite <- names, <- values, !length_map|].
    intros p a x v member field.
    assert (known : In (x,v) (bindings (inputs f) args)).
    { apply in_flat_map. now exists (p,a). }
    destruct (In_nth_error _ _ known) as [i H].
    assert (key : nth_error (flat_map labels (inputs f)) i = Some x).
    { now rewrite <- names, nth_error_map, H. }
    exists i. split; [exact (position_ok _ _ 0 _ _ numbers key)|].
    split; [exact key|now rewrite <- values, nth_error_map, H].
Qed.

Definition protected params args ranges :=
  flat_map (fun '(p,a) => match a with
    | Buffer c => if String.eqb (passing p) "in" then [(cap_base c,cap_length c)] else []
    | _ => []
    end) (combine params args) ++ ranges.

Definition covers c i := cap_base c <= i < cap_base c + cap_length c.

Lemma shared params args ranges p c :
  In (p,Buffer c) (combine params args) -> passing p = "in" ->
  In (cap_base c,cap_length c) (protected params args ranges).
Proof.
  intros member read. apply in_or_app. left. apply in_flat_map.
  exists (p,Buffer c). split; [assumption|]. now rewrite read; left.
Qed.

Lemma borrowed ranges base len i :
  In (base,len) ranges -> base <= i < base + len -> held ranges i = true.
Proof.
  intros member bounds. apply existsb_exists. exists (base,len). split; [assumption|].
  rewrite andb_true_iff, Nat.leb_le, Nat.ltb_lt. exact bounds.
Qed.

Lemma root origin params args c :
  Forall2 (fits origin) params args -> In c (roots (registers args)) ->
  exists p, In (p,Buffer c) (combine params args) /\ fits origin p (Buffer c).
Proof.
  induction 1 as [|p a ps args fit _ IH]; [contradiction|].
  destruct a as [n|g x y|cap].
  - intro H. destruct (IH H) as [q [member ok]]. exists q. split; [now right|exact ok].
  - intro H. destruct (IH H) as [q [member ok]]. exists q. split; [now right|exact ok].
  - intros [<-|tail].
    + exists p. split; [now left|exact fit].
    + destruct (IH tail) as [q [member ok]]. exists q. split; [now right|exact ok].
Qed.

Definition attributable params args ranges e :=
  match e with
  | Read i _ => exists p c, In (p,Buffer c) (combine params args) /\
      category p = "Span" /\ cap_perm_read c = true /\ covers c i
  | Write i _ => exists p c, In (p,Buffer c) (combine params args) /\
      category p = "Span" /\ passing p = "ref" /\ cap_perm_write c = true /\ covers c i /\
      held ranges i = false /\
      forall q other, In (q,Buffer other) (combine params args) ->
        passing q = "in" -> ~ covers other i
  end.

Lemma authorized origin params args ranges e :
  Forall2 (fits origin) params args ->
  licensed (roots (registers args)) e ->
  allowed origin (fun i => i) (held (protected params args ranges)) e ->
  attributable params args ranges e.
Proof.
  intros typed. destruct e as [i v|i v]; intros [c [member [_ [perm bounds]]]] ok;
    destruct (root _ _ _ _ typed member) as [p [binding [span [mode _]]]].
  - exists p,c. auto.
  - destruct ok as [_ [_ free]].
    assert (blocked : forall q other, In (q,Buffer other) (combine params args) ->
        passing q = "in" -> ~ covers other i).
    { intros q other hit read inside.
      pose proof (borrowed _ _ _ _ (shared _ _ ranges _ _ hit read) inside). congruence. }
    exists p,c. split; [assumption|]. split; [assumption|]. split.
    + destruct mode as [read|write]; [exfalso; exact (blocked p c binding read bounds)|exact write].
    + split; [exact perm|]. split; [exact bounds|]. split; [|exact blocked].
      unfold protected, held in free. rewrite existsb_app,orb_false_iff in free. exact (proj2 free).
Qed.

Definition published origin history params args ranges slots result seen :=
  let rs := registers args in
  let loans := protected params args ranges in
  let final := res_state result in
  st_slots final = slots /\ st_loans final = held loans /\
  (forall i, val_bounded_by_roots (roots rs) (st_regs final i)) /\
  Forall (attributable params args ranges) seen /\
  exists after,
    record origin (fun i => i) (held loans) history seen = Some after /\
    represents (roots rs) origin after (st_mem final) /\
    preserved (roots rs) origin history after /\
    (forall p c i, In (p,Buffer c) (combine params args) ->
      passing p = "in" -> covers c i ->
      B.last_write after (address origin i) = B.last_write history (address origin i)) /\
    (forall base len i, In (base,len) ranges -> base <= i < base + len ->
      B.last_write after (address origin i) = B.last_write history (address origin i)).

Theorem guarantees origin history params args ranges slots depth env code result seen :
  check origin params args = true ->
  StageEntry.invoke origin history (registers args) (protected params args ranges) slots
    depth env code = Some (result,seen) ->
  published origin history params args ranges slots result seen.
Proof.
  intros typed ran. apply exact in typed.
  destruct (publication _ _ _ _ _ _ _ _ _ _ ran)
    as [_ [slots_ok [loans_ok [caps [events [after [log [bytes [outside frame]]]]]]]]].
  unfold published. cbn zeta. split; [exact slots_ok|]. split; [exact loans_ok|].
  split; [exact caps|]. split.
  - pose proof (checked_accesses _ _ _ _ _ _ log) as legal.
    rewrite Forall_forall in events,legal |- *. intros e H.
    exact (authorized _ _ _ _ _ typed (events e H) (legal e H)).
  - exists after. split; [exact log|]. split; [exact bytes|]. split; [exact outside|]. split.
    + intros p c i member read inside. exact (frame _ _ _ (shared _ _ _ _ _ member read) inside).
    + intros base len i member inside. apply (frame base len i); [now apply in_or_app; right|exact inside].
Qed.

Definition initialized_bytes origin history args :=
  forall c i, In (Buffer c) args -> covers c i ->
    exists v, B.last_write history (address origin i) = Some v /\ (v < 256)%N.

Lemma roots_exact args c : In c (roots (registers args)) <-> In (Buffer c) args.
Proof.
  induction args as [|a args IH]; [reflexivity|].
  destruct a as [n|g x y|cap]; cbn [roots registers flat_map cells app In] in *; intuition congruence.
Qed.

Lemma physical origin history params args :
  check origin params args = true ->
  (StageEntry.check origin history (registers args) = true <-> initialized_bytes origin history args).
Proof.
  intros typed. apply exact in typed. unfold StageEntry.check. rewrite forallb_forall.
  split.
  - intros init c i member inside. apply roots_exact in member.
    destruct (root _ _ _ _ typed member) as [p [_ [_ [_ [tag _]]]]].
    specialize (init c member). rewrite tag in init. cbn [negb orb] in init.
    rewrite forallb_forall in init. specialize (init i (proj2 (in_seq _ _ _) inside)).
    unfold initialized in init. apply andb_true_iff in init as [_ last].
    destruct (B.last_write _ _) as [v|]; [|discriminate].
    exists v. split; [reflexivity|now apply N.ltb_lt].
  - intros init c member. apply orb_true_iff. right. rewrite forallb_forall.
    intros i inside. apply in_seq in inside.
    destruct (init c i (proj1 (roots_exact _ _) member) inside) as [v [last byte]].
    destruct (root _ _ _ _ typed member) as [p [_ [_ [_ [_ [_ [_ fits_end]]]]]]].
    unfold initialized. rewrite last,andb_true_iff,N.ltb_lt. split; [|exact byte].
    unfold in_range. apply N.ltb_lt. unfold address in *. lia.
Qed.

(* The header helper takes a static iteration allowance from the caller.
   A smaller allowance could return a partially cleared buffer as success. *)
Definition sufficient fn capacity args :=
  match args with
  | [Buffer c] => negb (String.eqb fn "PrepareSliceHeader") || (cap_length c <=? capacity)
  | _ => true
  end.

Definition accept_call fn capacity origin history args :=
  negb (String.eqb (snd (contract fn)) "") &&
  check origin (fst (contract fn)) args &&
  sufficient fn capacity args &&
  StageEntry.check origin history (registers args).

Definition legal fn capacity origin history args :=
  snd (contract fn) <> "" /\
  Forall2 (fits origin) (fst (contract fn)) args /\
  (forall c, fn = "PrepareSliceHeader" -> args = [Buffer c] -> cap_length c <= capacity) /\
  initialized_bytes origin history args.

Lemma enough fn capacity args :
  sufficient fn capacity args = true <->
  (forall c, fn = "PrepareSliceHeader" -> args = [Buffer c] -> cap_length c <= capacity).
Proof.
  split.
  - intros H c -> ->. now apply Nat.leb_le.
  - intro H. destruct args as [|[n|g x y|c] [|a rest]]; try reflexivity.
    cbn [sufficient]. destruct (String.eqb fn "PrepareSliceHeader") eqn:E; [|reflexivity].
    apply String.eqb_eq in E. apply Nat.leb_le. now apply H.
Qed.

Theorem admission fn capacity origin history args :
  accept_call fn capacity origin history args = true <-> legal fn capacity origin history args.
Proof.
  unfold accept_call, legal. rewrite !andb_true_iff, negb_true_iff, String.eqb_neq, enough, <- exact.
  destruct (check _ _ _) eqn:H; [rewrite (physical _ _ _ _ H); tauto|intuition discriminate].
Qed.

(* The installed arena carries one initialized byte and one outstanding
   loan bit per position. The call supplies neither a second origin nor a
   second list of ranges. Inventory capabilities use arena coordinates. *)
Record Arena := arena {
  origin : N;
  contents : list (N * bool);
  inventory : list CapVal
}.

Fixpoint snapshot o j (xs : list (N * bool)) : B.Stores :=
  match xs with
  | [] => []
  | (v,_) :: rest => (address o j, Some v) :: snapshot o (S j) rest
  end.

Fixpoint outstanding j (xs : list (N * bool)) :=
  match xs with
  | [] => []
  | (_,b) :: rest =>
      let later := outstanding (S j) rest in
      if b then (j,1) :: later else later
  end.

Definition history_of a := snapshot (origin a) 0 (contents a).
Definition loans_of a := outstanding 0 (contents a).

Lemma lookup o xs j i :
  B.last_write (snapshot o j xs) (address o (j+i)) = option_map fst (nth_error xs i) /\
  held (outstanding j xs) (j+i) =
    match nth_error xs i with Some (_,b) => b | None => false end.
Proof.
  revert i j. induction xs as [|[v b] xs IH]; intros [|i] j; try now split.
  - rewrite Nat.add_0_r. cbn [snapshot B.last_write nth_error outstanding].
    rewrite N.eqb_refl. split; [reflexivity|]. destruct b.
    + unfold held. cbn [existsb]. rewrite Nat.leb_refl, (proj2 (Nat.ltb_lt j (j+1)) ltac:(lia)). reflexivity.
    + clear IH. assert (above : j < S j) by lia. generalize dependent (S j).
      induction xs as [|[x y] xs IH]; intros k above; [reflexivity|].
      cbn [outstanding]. destruct y.
      * unfold held. cbn [existsb]. rewrite (proj2 (Nat.leb_gt k j) above). apply IH. lia.
      * apply IH. lia.
  - cbn [snapshot B.last_write nth_error outstanding].
    rewrite (proj2 (N.eqb_neq (address o j) (address o (j + S i))) ltac:(unfold address; lia)).
    replace (j + S i) with (S j + i) by lia.
    destruct (IH i (S j)) as [byte loan]. split; [exact byte|].
    destruct b; [|exact loan]. unfold held. cbn [existsb].
    rewrite (proj2 (Nat.ltb_ge (S j+i) (j+1)) ltac:(lia)), andb_false_r. exact loan.
Qed.

(* An absent slot has been retired. Project every remaining interval
   independently, so retiring one of two overlapping loans cannot reopen
   the shared bytes. A slot may also cover addresses outside this arena. *)
Definition live_at i (slot : option (nat * nat)) :=
  match slot with
  | Some (base,len) => (base <=? i) && (i <? base+len)
  | None => false
  end.

Definition mark (bytes : list N) table :=
  map (fun i => (nth i bytes 0%N, existsb (live_at i) table)) (seq 0 (List.length bytes)).

Definition suspended table i :=
  exists k base len, nth_error table k = Some (Some (base,len)) /\ base <= i < base+len.

Theorem loan_table a bytes table :
  contents a = mark bytes table ->
  forall i,
    B.last_write (history_of a) (address (origin a) i) = nth_error bytes i /\
    (held (loans_of a) i = true <-> i < List.length bytes /\ suspended table i).
Proof.
  intros image i. destruct (lookup (origin a) (contents a) 0 i) as [values bits].
  unfold history_of, loans_of. cbn [Nat.add] in values,bits.
  rewrite values, bits, image. unfold mark. rewrite nth_error_map, nth_error_seq.
  destruct (i <? List.length bytes) eqn:E.
  - apply Nat.ltb_lt in E. cbn [option_map fst Nat.add]. split.
    + symmetry. now apply nth_error_nth'.
    + rewrite existsb_exists. split.
      * intros [[[base len]|] [member active]]; [|discriminate].
        destruct (In_nth_error _ _ member) as [k index]. split; [exact E|].
        exists k,base,len. split; [exact index|].
        cbn [live_at] in active. now rewrite andb_true_iff, Nat.leb_le, Nat.ltb_lt in active.
      * intros [_ [k [base [len [index inside]]]]].
        exists (Some (base,len)). split; [exact (nth_error_In _ _ index)|].
        cbn [live_at]. now rewrite andb_true_iff, Nat.leb_le, Nat.ltb_lt.
  - apply Nat.ltb_ge in E. rewrite (proj2 (nth_error_None _ _) E).
    split; [reflexivity|]. split; [discriminate|lia].
Qed.

Definition installed a :=
  (origin a < 2^36 /\ address (origin a) (List.length (contents a)) <= 2^36)%N /\
  Forall (fun x => (fst x < 256)%N) (contents a) /\
  Forall (fun c => cap_tag c = true /\ cap_addr c = cap_base c /\
    cap_base c + cap_length c <= List.length (contents a)) (inventory a).

Definition delegated a args :=
  forall c, In (Buffer c) args ->
    exists parent, In parent (inventory a) /\ cap_authority_leq c parent.

Definition subset c parent :=
  cap_tag c &&
  implb (cap_perm_read c) (cap_perm_read parent) &&
  implb (cap_perm_write c) (cap_perm_write parent) &&
  (cap_base parent <=? cap_base c) &&
  (cap_base c + cap_length c <=? cap_base parent + cap_length parent).

Definition install fn capacity a args :=
  in_range (origin a) &&
  (address (origin a) (List.length (contents a)) <=? 2^36)%N &&
  forallb (fun x => (fst x <? 256)%N) (contents a) &&
  forallb (fun c => cap_tag c && (cap_addr c =? cap_base c) &&
    (cap_base c + cap_length c <=? List.length (contents a))) (inventory a) &&
  negb (String.eqb (snd (contract fn)) "") &&
  check (origin a) (fst (contract fn)) args &&
  sufficient fn capacity args &&
  forallb (fun c => existsb (subset c) (inventory a)) (roots (registers args)).

Lemma bounded_span a args c :
  installed a -> delegated a args -> In (Buffer c) args -> cap_tag c = true ->
  cap_base c + cap_length c <= List.length (contents a).
Proof.
  intros [_ [_ parents]] delegation member tag.
  destruct (delegation _ member) as [parent [hit bound]].
  rewrite Forall_forall in parents. specialize (parents _ hit).
  specialize (bound tag). lia.
Qed.

Lemma arena_byte a i :
  installed a -> i < List.length (contents a) ->
  exists v, B.last_write (history_of a) (address (origin a) i) = Some v /\ (v < 256)%N.
Proof.
  intros [_ [bytes _]] inside. apply nth_error_Some in inside.
  destruct (nth_error (contents a) i) as [[v b]|] eqn:E; [|contradiction].
  exists v. split.
  - unfold history_of. exact (eq_trans (proj1 (lookup _ _ 0 i)) (f_equal (option_map fst) E)).
  - rewrite Forall_forall in bytes. exact (bytes _ (nth_error_In _ _ E)).
Qed.

Lemma resident_bytes a args params :
  installed a -> delegated a args -> Forall2 (fits (origin a)) params args ->
  initialized_bytes (origin a) (history_of a) args.
Proof.
  intros valid delegation types c i member inside.
  destruct (root _ _ _ _ types (proj2 (roots_exact _ _) member)) as [p [_ [_ [_ [tag _]]]]].
  pose proof (bounded_span _ _ _ valid delegation member tag).
  apply arena_byte; [exact valid|]. unfold covers in inside. lia.
Qed.

Lemma implication b d : implb b d = true <-> (b = true -> d = true).
Proof. destruct b,d; intuition discriminate. Qed.

Theorem installation fn capacity a args :
  install fn capacity a args = true <->
  installed a /\ delegated a args /\ legal fn capacity (origin a) (history_of a) args.
Proof.
  unfold install, installed, legal, in_range.
  rewrite !andb_true_iff, N.ltb_lt, N.leb_le, negb_true_iff, String.eqb_neq, exact, enough.
  rewrite !forallb_forall, !Forall_forall.
  assert (agree : forall c parent, cap_tag c = true -> cap_tag parent = true ->
    (subset c parent = true <-> cap_authority_leq c parent)).
  { intros c parent tag parent_tag. unfold subset, cap_authority_leq.
    rewrite !andb_true_iff, !implication, !Nat.leb_le. tauto. }
  split.
  - intros [[[[[[[base top] bytes] parents] named] types] limit] roots_ok].
    assert (ready : installed a).
    { unfold installed. rewrite !Forall_forall. split; [tauto|]. split.
      - intros x member. now apply N.ltb_lt, bytes.
      - intros c member. specialize (parents c member).
        now rewrite !andb_true_iff, Nat.eqb_eq, Nat.leb_le in parents. }
    assert (auth : delegated a args).
    { intros c member. specialize (roots_ok c (proj2 (roots_exact _ _) member)).
      apply existsb_exists in roots_ok as [parent [hit subset_ok]].
      exists parent. split; [exact hit|].
      pose proof (parents _ hit) as P. rewrite !andb_true_iff in P.
      destruct (root _ _ _ _ types (proj2 (roots_exact _ _) member)) as [p [_ [_ [_ [tag _]]]]].
      now apply (agree _ _ tag (proj1 (proj1 P))). }
    split; [unfold installed in ready; now rewrite !Forall_forall in ready|].
    split; [exact auth|]. repeat (split; [assumption|]).
    exact (resident_bytes _ _ _ ready auth types).
  - intros [[[base top] [bytes parents]] [auth [named [types [limit _]]]]].
    repeat split; try assumption.
    + intros x member. now apply N.ltb_lt, bytes.
    + intros c member. rewrite !andb_true_iff, Nat.eqb_eq, Nat.leb_le.
      specialize (parents c member). tauto.
    + intros c member. destruct (auth _ (proj1 (roots_exact _ _) member)) as [parent [hit bound]].
      destruct (root _ _ _ _ types member) as [p [_ [_ [_ [tag _]]]]].
      apply existsb_exists. exists parent. split; [exact hit|].
      apply (agree c parent tag (proj1 (parents _ hit))). exact bound.
Qed.

(* Rebuild the resident bytes from the latest writes, retaining the
   installed authority and caller loans on every completed outcome. *)
Definition update a after :=
  arena (origin a)
    (map (fun i => (loaded (origin a) after i, held (loans_of a) i))
      (seq 0 (List.length (contents a)))) (inventory a).

Lemma octet o loans before seen after q :
  record o (fun i => i) loans before seen = Some after ->
  (exists v, B.last_write before q = Some v /\ (v < 256)%N) ->
  exists v, B.last_write after q = Some v /\ (v < 256)%N.
Proof.
  revert after. induction seen as [|e seen IH]; intros after ran init; [now injection ran as <-|].
  cbn [record] in ran. destruct (record _ _ _ _ _) as [mid|] eqn:H; [|discriminate].
  specialize (IH mid eq_refl init). destruct e as [i v|i v].
  - destruct (B.last_write mid (address o i)); [|discriminate].
    destruct (_ && _); [now injection ran as <-|discriminate].
  - destruct (_ && _) eqn:test; [|discriminate]. injection ran as <-.
    cbn [B.last_write]. destruct (N.eqb _ _); [|exact IH].
    rewrite !andb_true_iff, (N.ltb_lt v 256) in test. exists v. tauto.
Qed.

Lemma stable_admission a after loans seen :
  installed a ->
  record (origin a) (fun i => i) loans (history_of a) seen = Some after ->
  forall fn capacity args, install fn capacity (update a after) args = install fn capacity a args.
Proof.
  intros ok ran fn capacity args.
  assert (old : forallb (fun x => (fst x <? 256)%N) (contents a) = true).
  { destruct ok as [_ [bytes _]]. rewrite Forall_forall in bytes. rewrite forallb_forall.
    intros x member. now apply N.ltb_lt, bytes. }
  assert (fresh : forallb (fun x => (fst x <? 256)%N) (contents (update a after)) = true).
  { rewrite forallb_forall. intros x member. apply in_map_iff in member.
    destruct member as [i [<- hit]]. apply in_seq in hit.
    destruct (octet _ _ _ _ _ _ ran (arena_byte a i ok ltac:(lia))) as [v [E byte]].
    cbn [fst]. unfold loaded. rewrite E. now apply N.ltb_lt. }
  unfold install. rewrite old, fresh. cbn [update origin inventory contents].
  now rewrite length_map, length_seq.
Qed.

Lemma updated_positions a after loans seen :
  installed a -> record (origin a) (fun i => i) loans (history_of a) seen = Some after ->
  preserved (inventory a) (origin a) (history_of a) after ->
  forall i, held (loans_of (update a after)) i = held (loans_of a) i /\
    B.last_write (history_of (update a after)) (address (origin a) i) =
    B.last_write after (address (origin a) i).
Proof.
  intros ok ran outside i.
  destruct (lookup (origin a) (contents (update a after)) 0 i) as [bytes bits].
  cbn [update contents Nat.add] in bytes,bits.
  rewrite nth_error_map, nth_error_seq in bytes,bits.
  destruct (i <? List.length (contents a)) eqn:E.
  - apply Nat.ltb_lt in E.
    destruct (octet _ _ _ _ _ _ ran (arena_byte a i ok E)) as [v [value _]].
    split; [exact bits|]. cbn [option_map Nat.add fst] in bytes.
    unfold loaded in bytes. rewrite value in bytes. rewrite value. exact bytes.
  - apply Nat.ltb_ge in E.
    destruct (lookup (origin a) (contents a) 0 i) as [old prior].
    rewrite (proj2 (nth_error_None _ _) E) in old,prior. split.
    + exact (eq_trans bits (eq_sym prior)).
    + rewrite outside.
      * exact (eq_trans bytes (eq_sym old)).
      * intros j [c [member [_ [_ inside]]]] eq.
        destruct ok as [_ [_ parents]]. rewrite Forall_forall in parents.
        specialize (parents _ member). unfold address in eq. lia.
Qed.

Lemma parent_grant a args write i :
  delegated a args -> granted (roots (registers args)) write i ->
  granted (inventory a) write i.
Proof.
  intros auth [c [member [tag [perm inside]]]].
  destruct (auth _ (proj1 (roots_exact _ _) member)) as [p [hit le]].
  destruct (le tag) as [valid [read [store [lo hi]]]].
  exists p. split; [exact hit|]. split; [exact valid|]. split; [destruct write; auto|lia].
Qed.

Definition committed a params args r seen :=
  let loans := protected params args (loans_of a) in
  (forall i, val_bounded_by_roots (inventory a) (st_regs (res_state r) i)) /\
  Forall (licensed (inventory a)) seen /\
  exists after,
    record (origin a) (fun i => i) (held loans) (history_of a) seen = Some after /\
    preserved (inventory a) (origin a) (history_of a) after /\
    (forall fn capacity next, install fn capacity (update a after) next = install fn capacity a next) /\
    (forall bytes table, contents a = mark bytes table -> forall i,
      held (loans_of (update a after)) i = true <-> i < List.length bytes /\ suspended table i) /\
    forall i, held (loans_of (update a after)) i = held (loans_of a) i /\
      B.last_write (history_of (update a after)) (address (origin a) i) =
        B.last_write after (address (origin a) i) /\
      (held (loans_of a) i = true ->
        B.last_write after (address (origin a) i) =
          B.last_write (history_of a) (address (origin a) i)).

Theorem reentry a params args slots r seen :
  installed a -> delegated a args -> Forall2 (fits (origin a)) params args ->
  published (origin a) (history_of a) params args (loans_of a) slots r seen ->
  committed a params args r seen.
Proof.
  intros ok auth types [_ [_ [caps [rights [after [log [_ [outside _]]]]]]]].
  split.
  - intro i. specialize (caps i). destruct (st_regs _ i) as [v|c]; [exact I|].
    intro tag. destruct (caps tag) as [d [member child]].
    destruct (auth _ (proj1 (roots_exact _ _) member)) as [parent [hit bound]].
    exists parent. split; [exact hit|now apply (cap_authority_leq_trans _ d)].
  - split.
    + rewrite Forall_forall in rights |- *. intros e member. specialize (rights _ member).
      destruct e; destruct rights as [p [c [hit [_ perm]]]];
        apply (parent_grant _ _ _ _ auth); exists c;
        assert (known : In c (roots (registers args))) by
          (apply roots_exact; now apply in_combine_r in hit);
        destruct (root _ _ _ _ types known) as [q [_ [_ [_ [tag _]]]]];
        cbn; unfold covers in *; tauto.
    + assert (frame : preserved (inventory a) (origin a) (history_of a) after).
      { intros q H. apply outside. intros i grant. apply H, (parent_grant _ _ _ _ auth), grant. }
      exists after. split; [exact log|]. split; [exact frame|].
      split; [exact (stable_admission _ _ _ _ ok log)|].
      pose proof (updated_positions _ _ _ _ ok log frame) as updated. split.
      { intros bytes table matches i. rewrite (proj1 (updated i)).
        exact (proj2 (loan_table _ _ _ matches i)). }
      intro i. destruct (updated i) as [bits value].
      split; [exact bits|]. split; [exact value|].
      intro live. eapply loan_frame; [exact log|]. unfold protected, held.
      rewrite existsb_app. unfold held in live. now rewrite live, orb_true_r.
Qed.

(* Outer None is a malformed call. Inner None is denial during execution. *)
Definition start fn capacity origin history args ranges slots depth env code :=
  if accept_call fn capacity origin history args then
    Some (StageEntry.invoke origin history (registers args)
      (protected (fst (contract fn)) args ranges) slots depth env code)
  else None.

Theorem refusal fn capacity origin history args ranges slots depth env code :
  start fn capacity origin history args ranges slots depth env code = None <->
  ~ legal fn capacity origin history args.
Proof.
  unfold start. rewrite <- admission. destruct (accept_call _ _ _ _ _); intuition discriminate.
Qed.

(* Reserve every incoming register also at return, including the flattened
   ring and by-reference scalar updates. The [packet returns](native_stage0_projection.v#packet_statement)
   use two additional conventions. The success pair holds the copied length
   and the returned view. The header helper returns its narrowed span. *)
Definition positions fn :=
  let '(params,result) := contract fn in
  seq 0 (List.length (flat_map labels params)) ++
  match result with
  | "Unit" => []
  | "Span" => [2]
  | "Result" => [8;9]
  | _ => [result_register fn]
  end.

Definition available compact fn budget :=
  forallb (fun i => StageMachine.place compact i <? StageRoute.width budget) (positions fn).

Definition accepts (row : string * option
    (StageRoute.budget * StageRoute.budget * StageRoute.budget * StageRoute.budget)) :=
  match row with
  | (fn,Some (a,b,c,d)) =>
      available false fn a && available true fn b &&
      available false fn c && available true fn d
  | _ => false
  end.

Definition exit_tag r :=
  match r with
  | ResOk _ => StageMachine.Done
  | ResErrExit _ n => StageMachine.Failed n
  | ResTrap _ n => StageMachine.Fault n
  end.

Definition boundary compact fn env depth code p st budget source :=
  let n := StageRoute.width budget in
  let read := StageMachine.read compact n in
  let result := StageMachine.start compact p depth (StageLayout.link env) n
    (StageRoute.room budget) (StageLayout.lower [] code) st in
  (forall i, In i (positions fn) ->
    StageMachine.place compact i < n /\
    read (StageMachine.enter compact n st) i = st_regs st i) /\
  match source,result with
  | None,None => True
  | Some (r,seen), Some (tag,target,events) =>
      tag = exit_tag r /\ events = seen /\
      StageMachine.memory target = st_mem (res_state r) /\
      StageMachine.loans target = st_loans (res_state r) /\
      forall i, In i (positions fn) -> read target i = st_regs (res_state r) i
  | _,_ => False
  end.

Lemma realizes compact fn env depth code p st budget source :
  available compact fn budget = true ->
  StageRoute.verified compact env depth code p st budget source ->
  boundary compact fn env depth code p st budget source.
Proof.
  unfold available. rewrite forallb_forall. intros space [_ [result _]].
  assert (fits_bank : forall i, In i (positions fn) ->
      StageMachine.place compact i < StageRoute.width budget).
  { intros i H. now apply Nat.ltb_lt,space. }
  split.
  - intros i H. split; [now apply fits_bank|].
    unfold StageMachine.read. rewrite (space _ H).
    cbn [StageMachine.enter StageMachine.regs].
    now rewrite StageBank.encoded,(space _ H),StageMachine.inverse.
  - destruct source as [[r seen]|],
      (StageMachine.start _ _ _ _ _ _ _ _) as [[[tag target] events]|];
      try contradiction; try exact I.
    destruct result as [E [[M [L [R _]]] tag_ok]].
    split.
    + destruct r,tag; try contradiction; cbn [exit_tag]; congruence.
    + split; [symmetry; exact E|]. split; [symmetry; exact M|]. split; [symmetry; exact L|].
      intros i H. symmetry. apply StageRealization.lookup; [exact R|now apply fits_bank].
Qed.

Definition all_routes env depth rows fn code p st source :=
  let opt := StagePipeline.emit env code in
  let next := StagePipeline.dispatch env in
  exists a b c d,
    In (fn,Some (a,b,c,d)) (StageRoute.report env rows) /\
    StageRoute.verified_pair env depth code p st a b c d source /\
    boundary false fn env depth code p st a source /\
    boundary true fn env depth code p st b source /\
    boundary false fn next depth opt p st c source /\
    boundary true fn next depth opt p st d source.

Lemma four env depth rows fn code p st source :
  forallb accepts (StageRoute.report env rows) = true ->
  StageRoute.covered env depth rows fn code p st source ->
  all_routes env depth rows fn code p st source.
Proof.
  rewrite forallb_forall. intros fit [a [b [c [d [member verified]]]]].
  specialize (fit _ member). cbn [accepts] in fit. rewrite !andb_true_iff in fit.
  destruct fit as [[[A B] C] D]. exists a,b,c,d.
  split; [assumption|]. split; [assumption|].
  destruct verified as [_ [_ [_ [_ [ua [ub [oc [od _]]]]]]]].
  split; [now apply realizes|]. split; [now apply realizes|]. split; now apply realizes.
Qed.

Definition ordinary annotated client path digest capacity rows env depth fn code :=
  exists fs f,
    StageExport.decode_document (option_map fst (StageErasure.erased annotated))
      client path digest = Some fs /\
    In f fs /\ name f = fn /\ interpret f (StageExport.limit capacity f) = Some code /\
    (inputs f, output_type f) = contract fn /\
    forall origin history args ranges slots,
      legal fn capacity origin history args ->
      aligned f args /\
      let loans := protected (inputs f) args ranges in
      let st := initial origin history (registers args) loans slots in
      let p := StageGuard.byte_policy origin (fun a => a) (held loans) in
      let source := StageErasure.observe
        (StageErasure.load_before annotated client path digest capacity) fn p depth env st in
      start fn capacity origin history args ranges slots depth env code = Some source /\
      all_routes env depth rows fn code p st source /\
      forall r seen, source = Some (r,seen) ->
        published origin history (inputs f) args ranges slots r seen.

Lemma decoded annotated client path digest capacity rows fn code :
  StageErasure.load_before annotated client path digest capacity = Some rows ->
  In (fn,code) rows ->
  exists fs f,
    StageExport.decode_document (option_map fst (StageErasure.erased annotated))
      client path digest = Some fs /\
    In f fs /\ name f = fn /\ interpret f (StageExport.limit capacity f) = Some code.
Proof.
  unfold StageErasure.load_before.
  destruct (StageExport.decode_document _ _ _ _) as [fs|]; [|discriminate].
  intros all member. destruct (StageExport.collected _ _ _ _ all member) as [f [hit emit]].
  unfold StageExport.project in emit.
  destruct (interpret f _) eqn:E; [|discriminate]. injection emit as <- <-.
  exists fs,f. auto.
Qed.

Lemma general annotated erased sites client path digest capacity rows env depth fn code :
  StageErasure.matches annotated erased sites ->
  StageExport.load erased client path digest capacity = Some rows ->
  forallb (fun row => StageDelivery.check env depth (snd row)) rows = true ->
  Forall (fun row => snd row <> None) (StageRoute.report env rows) ->
  forallb accepts (StageRoute.report env rows) = true ->
  find (fun row => String.eqb (fst row) fn) rows = Some (fn,code) ->
  ordinary annotated client path digest capacity rows env depth fn code.
Proof.
  intros matches after checks costs fit found.
  pose proof (proj1 (find_some _ _ found)) as member.
  pose proof (eq_trans (StageErasure.projection _ _ _ client path digest capacity matches) after) as before.
  destruct (decoded _ _ _ _ _ _ _ _ before member)
    as [fs [f [decode [hit [named interprets]]]]].
  destruct (flattened _ _ _ interprets) as [same_interface packed]. rewrite named in same_interface.
  exists fs,f. do 4 (split; [assumption|]). split; [exact same_interface|].
  intros origin history args ranges slots ok.
  apply admission in ok. pose proof ok as good. unfold accept_call in good.
  rewrite !andb_true_iff, <- same_interface in good.
  destruct good as [[[_ typed] _] init]. split; [exact (packed _ _ typed)|].
  intros loans st p source.
  assert (runs : StageEntry.invoke origin history (registers args) loans slots depth env code = source).
  { assert (frame : framed code = true).
    { rewrite forallb_forall in checks. specialize (checks _ member). cbn [snd] in checks.
      unfold StageDelivery.check,StagePipeline.both,StagePipeline.check in checks.
      rewrite !andb_true_iff in checks. tauto. }
    unfold StageEntry.invoke,source,StageErasure.observe. rewrite before,found,init,frame.
    reflexivity. }
  split.
  - unfold start. rewrite ok, <- same_interface. f_equal. exact runs.
  - split.
    + apply four; [exact fit|].
      exact (StageRoute.coverage _ _ _ _ _ _ _ _ _ _ _ _ _ _ matches after checks costs found).
    + intros r seen H. rewrite H in runs. eapply guarantees; [exact typed|exact runs].
Qed.

Definition resident fn capacity a args slots depth env code :=
  if install fn capacity a args then
    start fn capacity (origin a) (history_of a) args (loans_of a) slots depth env code
  else None.

Definition represented annotated client path digest capacity rows env depth fn code :=
  ordinary annotated client path digest capacity rows env depth fn code /\
  forall a args slots,
    let params := fst (contract fn) in
    let loans := protected params args (loans_of a) in
    let st := initial (origin a) (history_of a) (registers args) loans slots in
    let p := StageGuard.byte_policy (origin a) (fun i => i) (held loans) in
    let source := StageErasure.observe
      (StageErasure.load_before annotated client path digest capacity) fn p depth env st in
    let call := resident fn capacity a args slots depth env code in
    (call = None <-> ~ (installed a /\ delegated a args /\
      legal fn capacity (origin a) (history_of a) args)) /\
    (install fn capacity a args = true ->
      call = Some source /\ all_routes env depth rows fn code p st source /\
      forall r seen, source = Some (r,seen) ->
        published (origin a) (history_of a) params args (loans_of a) slots r seen /\
        committed a params args r seen).

Theorem coverage annotated erased sites client path digest capacity rows env depth fn code :
  StageErasure.matches annotated erased sites ->
  StageExport.load erased client path digest capacity = Some rows ->
  forallb (fun row => StageDelivery.check env depth (snd row)) rows = true ->
  Forall (fun row => snd row <> None) (StageRoute.report env rows) ->
  forallb accepts (StageRoute.report env rows) = true ->
  find (fun row => String.eqb (fst row) fn) rows = Some (fn,code) ->
  represented annotated client path digest capacity rows env depth fn code.
Proof.
  intros matches after checks costs fit found.
  pose proof (general _ _ _ _ _ _ _ _ _ _ _ _ matches after checks costs fit found) as raw.
  split; [exact raw|]. intros a args slots params loans st p source call.
  unfold call, resident. rewrite <- installation. destruct (install _ _ _ _) eqn:ok.
  - apply installation in ok as [ready [auth legal_call]].
    destruct raw as [fs [f [_ [_ [_ [_ [interface runs]]]]]]].
    specialize (runs (origin a) (history_of a) args (loans_of a) slots legal_call).
    assert (keys : inputs f = params) by (unfold params; rewrite <- interface; reflexivity).
    rewrite keys in runs. destruct runs as [_ [entry [routes publication]]].
    rewrite entry. split; [intuition discriminate|]. intros _.
    split; [reflexivity|]. split; [exact routes|].
    intros r seen finished. specialize (publication r seen finished).
    split; [exact publication|]. exact (reentry _ _ _ _ _ _ ready auth (proj1 (proj2 legal_call)) publication).
  - intuition discriminate.
Qed.

Example resident_controls :
  let span b n r w := mkCapVal true b n b r w in
  let root := span 0 3 true true in
  let image := [(17%N,false); (23%N,true); (41%N,false)] in
  let a := arena 50%N image [root] in
  let fn := "PrepareAndValidatePacket" in
  let env : FuncEnv := fun _ => ([], IRUnknownOp 0, 0) in
  let args := [Buffer (span 0 2 true true); Buffer (span 2 1 true false)] in
  let check r := install fn 0 (arena 50%N image r) args in
  let store k := IRFrame [] (IRWrite 0 (EConst k) (EConst 42)) in
  let run k := resident fn 0 a args (init_frame_slots []) 8 env (store k) in
  let observe k := option_map (option_map (@snd StepRes (list event))) (run k) in
  let changed := update a ((50%N,Some 42%N) :: history_of a) in
  let project slots := loans_of (arena 50%N (mark [17%N;23%N;41%N] slots) [root]) in
  project [Some (0,2);Some (1,3)] = [(0,1);(1,1);(2,1)] /\
  project [None;Some (1,3)] = [(1,1);(2,1)] /\
  project [Some (0,2);None] = [(0,1);(1,1)] /\
  project [None;None] = [] /\
  project [Some (1,0);Some (3,2)] = [] /\
  check [root] = true /\ check [] = false /\
  check [span 0 3 true false] = false /\ check [span 0 3 false true] = false /\
  check [span 0 1 true true; span 1 2 true true] = false /\
  check [span 0 4 true true] = false /\
  check [mkCapVal false 0 3 0 true true] = false /\
  check [mkCapVal true 0 3 1 true true] = false /\
  check [span 0 2 true true; span 2 1 true false] = true /\
  install fn 0 (arena 68719476734%N image [root]) args = false /\
  install fn 0 (arena 68719476733%N image [root]) args = true /\
  install fn 0 (arena 50%N ((256%N,false) :: tl image) [root]) args = false /\
  loans_of a = [(1,1)] /\ observe 0%N = Some (Some [Write 0 42]) /\ observe 1%N = Some None /\
  contents changed = [(42%N,false); (23%N,true); (41%N,false)] /\
  install fn 0 changed args = true.
Proof. vm_compute. repeat split. Qed.

(* A writable capability supplied as an input still protects its interval.
   Repeat the same store after replacing the input with an alias. *)
Example controls :
  let span := fun base n => Buffer (mkCapVal true base n base true true) in
  let history := [(10%N,Some 23%N);(11%N,Some 24%N)] in
  let packet := "PrepareAndValidatePacket" in
  let env : FuncEnv := fun _ => ([], IRUnknownOp 0, 0) in
  let store := IRFrame [] (IRWrite 0 (EConst 0) (EConst 42)) in
  let run args loans := start packet 0 10%N history args loans (init_frame_slots []) 8 env store in
  let observe args loans := option_map (option_map (@snd StepRes (list event))) (run args loans) in
  let header capacity h := accept_call "PrepareSliceHeader" capacity 10%N h [span 0 2] in
  let submit g := [Header g 6 3; span 0 1; span 1 1; Word 1; Word 2; Word 0;
                   span 2 0; Word 0; Word 0; Word 4] in
  let slot arg := accept_call "SlotStateCode" 0 0%N [] [Word arg] in
  let declaration ty result := Frame "LowByte" [Param "v" "byval" ty SlotInt]
      result [("v",SlotInt)] (Block [Return (Var "v")]) in
  let generation order := Frame "InitGeneration" (fst (contract "InitGeneration"))
      "bool" (map (fun x => (x,SlotInt)) order) (Block []) in
  interface (generation ["ring";"generation"]) = true /\
  interface (generation ["generation";"ring"]) = false /\
  interface (declaration "u32" "u8") = true /\
  available true packet (StageRoute.Limits 10 0 0 0) = true /\
  available true packet (StageRoute.Limits 9 0 0 0) = false /\
  available false "Submit" (StageRoute.Limits 22 0 0 0) = false /\
  interface (declaration "u8" "u8") = false /\
  interface (declaration "u32" "u32") = false /\
  accept_call "NoSuchFunction" 0 0%N [] [] = false /\
  header 2 history = true /\ header 1 history = false /\ header 2 (tl history) = false /\
  slot 5%N = true /\ slot 6%N = false /\
  accept_call "ReadU32" 0 10%N history [span 0 1;Word 18446744073709551615] = true /\
  accept_call "ReadU32" 0 10%N history [span 0 1;Word 18446744073709551616] = false /\
  accept_call "Submit" 0 10%N history (submit 4294967295%N) = true /\
  accept_call "Submit" 0 10%N history (submit 4294967296%N) = false /\
  firstn 5 (registers (submit 3%N)) =
    [VInt 3; VInt 6; VInt 3; VCap (mkCapVal true 0 1 0 true true);
     VCap (mkCapVal true 1 1 1 true true)] /\
  observe [span 0 1; span 1 1] [] = Some (Some [Write 0 42]) /\
  observe [span 0 1; span 0 1] [] = Some None /\
  observe [span 0 1; span 1 1] [(0,1)] = Some None /\
  observe [span 0 1] [] = None /\ observe [Word 1; span 1 1] [] = None /\
  observe [Buffer (mkCapVal false 0 1 0 true true); span 1 1] [] = None /\
  observe [Buffer (mkCapVal true 0 1 1 true true); span 1 1] [] = None /\
  observe [span 0 1; span 2 1] [] = None /\
  accept_call "PrepareSliceHeader" 0 68719476736%N [] [span 0 0] = false.
Proof. vm_compute. repeat split. Qed.

End StageRepresentation.
