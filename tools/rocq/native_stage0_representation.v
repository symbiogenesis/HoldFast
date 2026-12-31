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

Definition represented annotated client path digest capacity rows env depth fn code :=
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
