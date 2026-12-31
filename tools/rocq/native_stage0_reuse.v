(* SPDX-License-Identifier: Apache-2.0 *)
(* Record the providers selected by the [inliner](native_stage0_inline.v#candidate)
   while the call sites are still present. Compare terms before specialization
   so that removing a branch cannot hide a change to a copied definition. *)
From Stdlib Require Import Strings.String Lists.List NArith.NArith Arith.PeanoNat Bool.Bool.
Require Import native_stage0_ir native_stage0_opt native_stage0_control native_stage0_loops native_stage0_specialize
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

(* Two applications of the [verified pipeline](native_stage0_pipeline.v#verified)
   can erase the last call to a wrapper whose body already contains a copy.
   Keep the qualified path and original entry for both generations. *)
Module StageProviders.
Import StageReuse.
Local Open Scope string_scope.
Local Open Scope nat_scope.

Definition Entry := (list SlotKind * IRStmt * nat)%type.
Inductive Binding := Provide (implementation : Entry) | ExportAs (target : string).
Definition Table := list (string * string * Binding).
Record Build := Link {
  imports : nat -> string * string;
  symbols : Table
}.

(* Require a unique definition at each hop, including the public alias.
   A simple path visits at most as many names as the table contains. *)
Fixpoint resolve (fuel : nat) (entries : Table) name signature : option (list string * Entry) :=
  match fuel with
  | O => None
  | S k =>
    match filter (fun row => String.eqb (fst (fst row)) name) entries with
    | [(_,typ,binding)] =>
      if String.eqb typ signature then
        match binding with
        | Provide body => Some ([name],body)
        | ExportAs next =>
          option_map (fun '(path,body) => (name :: path,body)) (resolve k entries next signature)
        end
      else None
    | _ => None
    end
  end.

Definition provider build id :=
  let '(name,signature) := imports build id in
  let entries := symbols build in
  resolve (List.length entries) entries name signature.

Definition linked build : FuncEnv := fun id =>
  match provider build id with
  | Some (_,body) => body
  | None => ([],IRUnknownOp id,0)
  end.

Definition same_interface old fresh id :=
  let '(a,x) := imports old id in let '(b,y) := imports fresh id in
  match provider old id, provider fresh id with
  | Some _, Some _ => (String.eqb a b && String.eqb x y)%bool
  | _, _ => false
  end.

(* Require the complete reachable call graph before reusing even an
   opaque caller. An unresolved import cannot stand in for a trap. *)
Fixpoint complete fuel build code :=
  match fuel with
  | O => false
  | S k =>
    forallb (fun site =>
      match provider build (fst (fst site)) with
      | Some (_,(_,body,_)) => complete k build body
      | None => false
      end) (sites code)
  end.

Definition closed build code := complete (S (List.length (symbols build))) build code.

Definition path_dec (x y : list string * Entry) : {x = y} + {x <> y}.
Proof. repeat first [apply string_dec | apply stmt_dec | decide equality]. Defined.

Definition stable old fresh id :=
  match provider old id, provider fresh id with
  | Some before, Some after =>
    if path_dec before after then same_interface old fresh id else false
  | _, _ => false
  end.

Definition lineage env code :=
  let through id := id :: copied env (snd (fst (env id))) in
  (copied env code ++ flat_map through (copied (dispatch env) (emit env code)))%list.

Inductive Policy := OpaqueCall | TwoPass.
Definition compile policy env code :=
  match policy with OpaqueCall => code | TwoPass => emit (dispatch env) (emit env code) end.
Definition target policy env :=
  match policy with OpaqueCall => env | TwoPass => dispatch (dispatch env) end.

Definition reusable policy old fresh prior code :=
  let a := linked old in let b := linked fresh in
  if stmt_dec prior code then
    (closed old prior && closed fresh code &&
     forallb (fun site => same_interface old fresh (fst (fst site))) (sites code) &&
     match policy with
     | OpaqueCall => true
     | TwoPass =>
       let once := emit a code in
       reuse a b code code && reuse (dispatch a) (dispatch b) once once &&
       forallb (stable old fresh) (lineage a code)
     end)%bool
  else false.

Theorem linked_inputs policy old fresh prior code :
  reusable policy old fresh prior code = true ->
  closed old prior = true /\ closed fresh code = true.
Proof.
  unfold reusable. destruct (stmt_dec prior code); [|discriminate].
  rewrite !Bool.andb_true_iff. now intros [[both _] _].
Qed.

Theorem same_copies old fresh prior code id :
  reusable TwoPass old fresh prior code = true ->
  In id (lineage (linked old) code) ->
  exists path entry, provider old id = Some (path,entry) /\ provider fresh id = Some (path,entry).
Proof.
  unfold reusable. destruct (stmt_dec prior code); [|discriminate].
  rewrite !Bool.andb_true_iff. intros [_ [_ agree]] member.
  apply (proj1 (forallb_forall _ _) agree) in member.
  unfold stable in member.
  destruct (provider old id) as [[path entry]|], (provider fresh id) as [[p updated]|]; try discriminate.
  destruct (path_dec _ _) as [same_path|]; [|discriminate].
  exists path,entry. now rewrite same_path.
Qed.

Definition rebuild_one policy old fresh prior code :=
  if reusable policy old fresh prior code
  then compile policy (linked old) prior
  else compile policy (linked fresh) code.

Theorem exact_build policy old fresh prior code :
  rebuild_one policy old fresh prior code = compile policy (linked fresh) code.
Proof.
  unfold rebuild_one, reusable. destruct (stmt_dec prior code) as [->|]; [|reflexivity].
  destruct policy; [now destruct (_ && _)%bool|].
  destruct (_ && _)%bool eqn:H; [|reflexivity].
  rewrite !Bool.andb_true_iff in H. destruct H as [_ [[first second] _]].
  unfold compile. rewrite (valid _ _ _ _ second). now rewrite (valid _ _ _ _ first).
Qed.

Theorem preservation policy old fresh prior code :
  StagePass.preserves (linked fresh) code (target policy (linked fresh))
    (rebuild_one policy old fresh prior code).
Proof.
  rewrite exact_build. destruct policy.
  - split; [intros; reflexivity|auto].
  - eapply StagePass.compose; apply StagePipeline.verified.
Qed.

Corollary guarded policy old fresh prior code :
  StageControl.equivalent (linked fresh) code (target policy (linked fresh))
    (rebuild_one policy old fresh prior code).
Proof. apply StagePass.guarded, preservation. Qed.

Definition api := "u32 -> u32".
Definition forwarding :=
  IRFrame [SlotInt;SlotInt]
    (IRSeq (IRCall 5 [0] 1) (IRValAssign 6 (EVar 1))).
Definition client := IRCall 8 [0] 2.
Definition required id :=
  (if id =? 8 then "Public.Index" else "Library.Slot",api).
Definition packages owner code :=
  Link required [("Public.Index",api,ExportAs "Adapter.Index");
                 ("Adapter.Index",api,Provide ([],forwarding,6));
                 ("Library.Slot",api,ExportAs "Bridge.Slot");
                 ("Bridge.Slot",api,ExportAs owner);
                 (owner,api,Provide ([],code,6))].

Definition original := packages "Provider.Slot" (slot 63).
Definition changed := packages "Provider.Slot" (slot 127).
Definition redirect :=
  Link required [("Public.Index",api,ExportAs "Adapter.Index");
                 ("Adapter.Index",api,Provide ([],forwarding,6));
                 ("Library.Slot",api,ExportAs "Provider.Slot");
                 ("Provider.Slot",api,Provide ([],slot 63,6))].
Definition probe policy build code :=
  let st := mkState (fun _ => 0%N) (fun _ => VInt 65) (init_frame_slots []) (fun _ => false) in
  match eval_stage0 24 (target policy (linked build)) code st with
  | Some (ResOk final) => Some (st_regs final 2)
  | _ => None
  end.

Example relocation_free :
  let old := linked original in
  provider original 5 = Some (["Library.Slot";"Bridge.Slot";"Provider.Slot"],([],slot 63,6)) /\
  copied old client = [] /\ copied (dispatch old) (emit old client) = [8] /\
  lineage old client = [8;5] /\
  sites (compile TwoPass old client) = [] /\
  compile TwoPass old client = IRValAssign 2 (EBin BAnd (EVar 0) (EConst 63)) /\
  reusable TwoPass original original client client = true /\
  reusable TwoPass original changed client client = false /\
  probe TwoPass changed (compile TwoPass old client) = Some (VInt 1) /\
  probe TwoPass changed (rebuild_one TwoPass original changed client client) = Some (VInt 0).
Proof. vm_compute. repeat split. Qed.

Example opaque_relink :
  reusable OpaqueCall original changed client client = true /\
  sites (compile OpaqueCall (linked original) client) = [(8,[0],2)] /\
  probe OpaqueCall original client = Some (VInt 1) /\
  probe OpaqueCall changed (rebuild_one OpaqueCall original changed client client) = Some (VInt 0).
Proof. vm_compute. repeat split. Qed.

(* Even byte-for-byte identical optimized terms can have different
   owners or different pre-specialization dependencies. *)
Example origin_controls :
  let renamed := packages "Replacement.Slot" (slot 63) in
  let cold := packages "Provider.Slot"
    (IRFrame [SlotInt;SlotInt] (IRSeq (IRValAssign 1 (mask 63))
      (IRBranch (EBin BLt (EVar 1) (EConst 64)) (IRValAssign 6 (EVar 1)) (IRValAssign 6 (EConst 9))))) in
  let old := linked original in
  compile TwoPass old client = compile TwoPass (linked renamed) client /\
  compile TwoPass old client = compile TwoPass (linked cold) client /\
  compile TwoPass old client = compile TwoPass (linked redirect) client /\
  reusable TwoPass original renamed client client = false /\
  reusable TwoPass original redirect client client = false /\
  reusable OpaqueCall original redirect client client = true /\
  reusable TwoPass original cold client client = false /\
  reusable OpaqueCall original changed client (IRCall 5 [0] 2) = false.
Proof. vm_compute. repeat split. Qed.

Example malformed :
  let cycle := Link required [("Public.Index",api,ExportAs "Cycle.Index");
                             ("Cycle.Index",api,ExportAs "Public.Index")] in
  let conflict := Link required (("Public.Index",api,ExportAs "Other.Index") :: symbols original) in
  let wrong := Link required [("Public.Index",api,ExportAs "Bad.Index");
                              ("Bad.Index","u64 -> u64",Provide ([],forwarding,6))] in
  let missing := Link required (firstn 2 (symbols original)) in
  let recursive := Link required [("Public.Index",api,Provide ([],client,2))] in
  provider cycle 8 = None /\ provider conflict 8 = None /\ provider wrong 8 = None /\
  same_interface original missing 8 = true /\
  reusable OpaqueCall original missing client client = false /\
  reusable TwoPass original recursive client client = false /\
  reusable TwoPass original cycle client client = false /\
  reusable OpaqueCall original wrong client client = false /\
  reusable OpaqueCall original (Link required []) client client = false.
Proof. vm_compute. repeat split. Qed.
End StageProviders.
