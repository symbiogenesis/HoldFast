(* SPDX-License-Identifier: Apache-2.0 *)
(* Execute the [lowered terms](native_stage0_layout.v#lower) with a
   bounded register file and [tagged granules](native_stage0_bank.v#cell).
   Static callees save the active window before argument permutation.
   Every activation pays for overflow and every frame pays its padded size. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
Require Import native_stage0_ir native_stage0_trace native_stage0_guard native_stage0_frames
  native_stage0_layout native_stage0_bank.
Import NativeStage0IR StageTrace StageLayout StageBank ListNotations.
Local Open Scope nat_scope.

Module StageMachine.

(* The source projection reserves 80 and 81 for the long copy loop.
   A permutation moves both into a gap in the service register table.
   The reverse moves keep programs using the gap meaningful, so the
   [report](native_stage0_certificate.v#report) can reject a cost increase. *)
Section Allocation.
Context (compact : bool).

Definition place i :=
  if compact then
    if i =? 80 then 44 else if i =? 81 then 45 else
    if i =? 44 then 80 else if i =? 45 then 81 else i
  else i.

Theorem inverse i : place (place i) = i.
Proof.
  unfold place. destruct compact; [|reflexivity].
  destruct (i =? 80) eqn:A; [apply Nat.eqb_eq in A; now subst|].
  destruct (i =? 81) eqn:B; [apply Nat.eqb_eq in B; now subst|].
  destruct (i =? 44) eqn:C; [apply Nat.eqb_eq in C; now subst|].
  destruct (i =? 45) eqn:D; [apply Nat.eqb_eq in D; now subst|].
  now rewrite A,B,C,D.
Qed.

Lemma different i j : (place i =? place j) = (i =? j).
Proof.
  destruct (i =? j) eqn:H; [apply Nat.eqb_eq in H; subst; apply Nat.eqb_refl|].
  apply Nat.eqb_neq. intro E. apply Nat.eqb_neq in H.
  apply H. rewrite <- (inverse i), <- (inverse j), E. reflexivity.
Qed.

Fixpoint expression e :=
  match e with
  | EConst _ => 0
  | EUn _ x => expression x
  | EBin _ x y => Nat.max (expression x) (expression y)
  | EVar r | ECapTag r | ECapBase r | ECapLen r | ECapReadPerm r | ECapWritePerm r => S (place r)
  end.

Fixpoint arguments (ids : list nat) :=
  match ids with [] => 0 | i :: tail => Nat.max (S (place i)) (arguments tail) end.

Fixpoint count code :=
  match code with
  | IRValAssign dst x => Nat.max (S (place dst)) (expression x)
  | IRRead dst cap idx => Nat.max (S (place dst)) (Nat.max (S (place cap)) (expression idx))
  | IRWrite cap idx v => Nat.max (S (place cap)) (Nat.max (expression idx) (expression v))
  | IRCap dst src _ => Nat.max (S (place dst)) (S (place src))
  | IRSpillCap _ src | IRSpillInt _ src | IRReloadCap src _ | IRReloadInt src _ => S (place src)
  | IRSeq a b => Nat.max (count a) (count b)
  | IRBranch c a b => Nat.max (expression c) (Nat.max (count a) (count b))
  | IRLoop _ c a => Nat.max (expression c) (count a)
  | IRFrame _ body => count body
  | IRCall _ args dst => Nat.max (S (place dst)) (arguments args)
  | _ => 0
  end.

Definition span (args : list nat) body src := Nat.max (S (place src)) (Nat.max (length args) (count body)).
Definition bill n child := saved n + overflow child.

Fixpoint peak search (env : FuncEnv) n code :=
  match search with
  | O => None
  | S d =>
    let next := peak d env n in
    match code with
    | IRSeq a b | IRBranch _ a b => StageFrames.join (next a) (next b)
    | IRLoop _ _ body => next body
    | IRFrame ks body => option_map (Nat.add (bytes ks)) (next body)
    | IRCall f args _ =>
      match env f with
      | ([],body,src) =>
        let child := span args body src in
        option_map (Nat.add (bill n child)) (peak d env child body)
      | _ => None
      end
    | IRUnknownOp _ => None
    | _ => Some 0
    end
  end.

Record state := Machine {
  memory : nat -> N;
  regs : file;
  private : bank;
  loans : nat -> bool
}.
Definition frame s m := Machine (memory s) (regs s) m (loans s).
Definition write s i v := Machine (memory s) (assign (regs s) (place i) v) (private s) (loans s).
Definition read n s i := if place i <? n then fetch (regs s) (place i) else VInt 0.
Definition enter n s :=
  Machine (st_mem s) (encode (fun i => if i <? n then st_regs s (place i) else VInt 0))
    empty (st_loans s).
Inductive exit := Done | Failed (reason : N) | Fault (reason : N).
Definition answer := option (exit * state * list event).
Definition back m (x : exit * state * list event) :=
  let '(out,s,log) := x in (out,frame s m,log).

Definition return_to child m cold stack held dst src (x : exit * state * list event) :=
  let '(out,s,log) := x in
  let base := Machine (memory s) (restore m cold) stack held in
  match out with
  | Done => (Done,write base dst (read child s src),log)
  | Failed e => (Done,write base dst (VInt e),log)
  | Fault e => (Fault e,base,log)
  end.

Definition valid c right a :=
  cap_tag c && right && (cap_base c <=? a) && (a <? cap_base c + cap_length c).

Fixpoint run (p : StageGuard.Policy) depth (env : FuncEnv) n room code s log : answer :=
  match depth with
  | O => None
  | S d =>
    let step := run p d env n room in
    let both a b :=
      match step a s log with
      | Some (Done,t,seen) => step b t seen
      | stopped => stopped
      end in
    let ok t := Some (Done,t,log) in
    let trap e := Some (Fault (N.of_nat e),s,log) in
    let r := read n s in
    match code with
    | IRValAssign dst x =>
      match eval_expr r x with Some v => ok (write s dst (VInt v)) | None => trap 1 end
    | IRRead dst cap idx =>
      match eval_expr r idx,r cap with
      | Some off,VCap c =>
        let a := cap_addr c + N.to_nat off in
        if valid c (cap_perm_read c) a then
          if p a None then
            let v := memory s a in Some (Done,write s dst (VInt v),Read a v :: log)
          else None
        else trap 2
      | _,_ => trap 2
      end
    | IRWrite cap idx x =>
      match eval_expr r idx,eval_expr r x,r cap with
      | Some off,Some v,VCap c =>
        let a := cap_addr c + N.to_nat off in
        if valid c (cap_perm_write c) a then
          if p a (Some v) then
            Some (Done,Machine (upd_mem (memory s) a v) (regs s) (private s) (loans s),Write a v :: log)
          else None
        else trap 3
      | _,_,_ => trap 3
      end
    | IRCap dst src op =>
      match r src with
      | VCap c =>
        match eval_cap_op op c with Some v => ok (write s dst (VCap v)) | None => trap 4 end
      | _ => trap 4
      end
    | IRSpillCap u src => ok (frame s (store (private s) SlotCap u (r src)))
    | IRReloadCap dst u =>
      ok (write s dst (VCap (reload_slot_cap SlotCap (load (private s) SlotCap u))))
    | IRSpillInt u src =>
      match r src with
      | VInt v => ok (frame s (store (private s) SlotInt u (VInt v)))
      | VCap _ => trap 6
      end
    | IRReloadInt dst u => ok (write s dst (load (private s) SlotInt u))
    | IRSeq a b => both a b
    | IRBranch test yes no =>
      match eval_expr r test with
      | Some v => step (if N.eqb v 0 then no else yes) s log
      | None => trap 7
      end
    | IRLoop O _ _ => ok s
    | IRLoop (S k) test body =>
      match eval_expr r test with
      | Some v => if N.eqb v 0 then ok s else both body (IRLoop k test body)
      | None => trap 8
      end
    | IRFrame ks body =>
      if bytes ks <=? room then
        option_map (back (private s)) (run p d env n (room - bytes ks) body (frame s empty) log)
      else None
    | IRCall f args dst =>
      match env f with
      | ([],body,src) =>
        let child := span args body src in
        if bill n child <=? room then
          let initial := Machine (memory s)
              (encode (fun i => if i <? child then init_callee_regs_list args r 0 (place i) else VInt 0))
              empty (fun _ => false) in
          option_map (return_to child (suspend (regs s)) (soft (regs s)) (private s) (loans s) dst src)
            (run p d env child (room - bill n child) body initial log)
        else None
      | _ => None
      end
    | IRLoanAcquire i => ok (Machine (memory s) (regs s) (private s) (upd_loan (loans s) i true))
    | IRLoanRestore i => ok (Machine (memory s) (regs s) (private s) (upd_loan (loans s) i false))
    | IRFailExit e => Some (Failed e,s,log)
    | IRUnknownOp _ => None
    | _ => ok s
    end
  end.

Definition start p depth env n room code s :=
  if overflow n <=? room then
    run p depth env n (room - overflow n) code (enter n s) []
  else None.

End Allocation.
End StageMachine.
