(* SPDX-License-Identifier: Apache-2.0 *)
(* Record the providers selected by the [inliner](native_stage0_inline.v#candidate)
   while the call sites are still present. Compare terms before specialization
   so that removing a branch cannot hide a change to a copied definition. *)
From Stdlib Require Import Strings.String Lists.List NArith.NArith Arith.PeanoNat.
Require Import native_stage0_ir native_stage0_opt native_stage0_loops native_stage0_specialize
  native_stage0_inline native_stage0_pipeline native_stage0_erasure native_stage0_export.
Import NativeStage0IR StagePipeline ListNotations.
Local Open Scope nat_scope.

Module StageReuse.

Definition sites := collect_sites (fun op => match op with
  | IRCall id args dst => [(id,args,dst)]
  | _ => []
  end).

Definition inspect (env : FuncEnv) (site : nat * list nat * nat) :=
  let '(id,args,dst) := site in
  match StageInline.candidate (middle env) id args dst with
  | Some _ => Some (id,env id)
  | None => None
  end.

Definition dependencies env code := map (inspect env) (sites (prepare code)).
Definition copied env code :=
  flat_map (fun item => match item with Some (id,_) => [id] | None => [] end) (dependencies env code).

Lemma decision old fresh id args dst :
  inspect old (id,args,dst) = inspect fresh (id,args,dst) ->
  StageInline.candidate (middle old) id args dst = StageInline.candidate (middle fresh) id args dst.
Proof.
  unfold inspect.
  destruct (StageInline.candidate (middle old) id args dst) eqn:A,
           (StageInline.candidate (middle fresh) id args dst) eqn:B; try discriminate; try reflexivity.
  injection 1 as same. rewrite <- A, <- B.
  unfold StageInline.candidate, middle, StageSpecialize.output, NativeStage0Opt.opt_env, StagePass.map_env.
  now rewrite same.
Qed.

Lemma unchanged old fresh code :
  (forall site, In site (sites code) -> inspect old site = inspect fresh site) ->
  StageInline.transform (middle old) code = StageInline.transform (middle fresh) code.
Proof.
  induction code; intro H; cbn [StageInline.transform]; try reflexivity.
  1-2: rewrite IHcode1, IHcode2; try reflexivity;
    intros site member; apply H; apply in_or_app; auto.
  1-2: now rewrite IHcode.
  now rewrite (decision old fresh callee arg_regs ret_dst (H _ (or_introl eq_refl))).
Qed.

Theorem reproduce old fresh code :
  dependencies old code = dependencies fresh code -> emit old code = emit fresh code.
Proof.
  unfold dependencies, emit, StageInline.emit. intro same. f_equal. apply unchanged.
  revert same. generalize (sites (prepare code)). intro xs.
  induction xs as [|x xs IH]; intros H site member; [contradiction|].
  cbn [map] in H. injection H as head tail. destruct member as [<-|other]; [exact head|now apply IH].
Qed.

Definition stmt_dec (x y : IRStmt) : {x = y} + {x <> y}.
Proof. repeat decide equality. Defined.

Definition recorded env code := (code,dependencies env code).

Definition same (x y : IRStmt * list (option (nat * (list SlotKind * IRStmt * nat)))) :
    {x = y} + {x <> y}.
Proof. repeat first [apply stmt_dec | decide equality]. Defined.

Definition reuse old fresh prior code :=
  if same (recorded old prior) (recorded fresh code) then true else false.

Theorem valid old fresh prior code :
  reuse old fresh prior code = true -> emit old prior = emit fresh code.
Proof.
  unfold reuse, recorded. destruct (same _ _) as [E|]; [|discriminate].
  injection E as -> deps. intros _. now apply reproduce.
Qed.

(* Only the caller's emitted term can be retained. All remaining calls
   dispatch through the current environment, including those reached
   through other retained callers. *)
Definition select old fresh prior code :=
  if reuse old fresh prior code then emit old prior else emit fresh code.

Definition rebuild old fresh (previous current : list (string * IRStmt)) :=
  map (fun '(name,code) =>
    (name, match find (fun row => String.eqb (fst row) name) previous with
           | Some (_,prior) => select old fresh prior code
           | None => emit fresh code
           end)) current.

Theorem exact_rebuild old fresh previous current :
  rebuild old fresh previous current = optimized fresh current.
Proof.
  unfold rebuild, optimized. apply map_ext. intros [name code].
  destruct (find _ previous) as [[label prior]|]; [|reflexivity].
  unfold select. destruct (reuse _ _ _ _) eqn:R; [rewrite (valid _ _ _ _ R)|]; reflexivity.
Qed.

Theorem replay old fresh previous current bytes client path digest capacity before after name p st :
  StageExport.load bytes client path digest capacity = Some current ->
  table fresh before after current = true ->
  StageErasure.observe (StageExport.load bytes client path digest capacity) name p before fresh st =
  StageErasure.observe (Some (rebuild old fresh previous current)) name p after (dispatch fresh) st.
Proof.
  intro loaded. rewrite loaded, exact_rebuild. apply execution.
Qed.

Definition answer env code n :=
  let st := mkState (fun _ => 0%N) (fun _ => VInt n) (init_frame_slots []) (fun _ => false) in
  match eval_stage0 16 (dispatch env) code st with
  | Some (ResOk s) => Some (st_regs s 2)
  | _ => None
  end.

Example controls :
  let inner := IRCall 5 [0] 6 in
  let outer := IRCall 8 [0] 2 in
  let env m : FuncEnv := fun id => if id =? 8 then ([],inner,6) else ([],slot m,6) in
  let old := env 63%N in let fresh := env 127%N in
  copied old inner = [5] /\ copied old outer = [] /\
  reuse old fresh inner inner = false /\ reuse old fresh outer outer = true /\
  reuse old (env 31%N) inner inner = false /\
  reuse old old inner (IRCall 4 [0] 6) = false /\
  answer old (emit old outer) 65%N = Some (VInt 1) /\
  answer fresh (emit old outer) 65%N = Some (VInt 0).
Proof. vm_compute. repeat split. Qed.
End StageReuse.
