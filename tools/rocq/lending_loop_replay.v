(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Arith.PeanoNat NArith.NArith.
Require Import sync_core lending_loop_lowering lending_loop_resources LendingTrial LendingRows.
Import ListNotations SyncCore LendingLoopLowering HoldFast_LendingLoopLoweringTrial.

(* Check the [emitted filter](../toolchain/lending_loop_lowering.py#QUALIFICATION_SOURCE)
   against the independently executed core, the operation model and the
   recorded C calls. Each row includes its input and the surrounding bytes. *)
Module LendingReplay.
Local Open Scope nat_scope.

Definition bit (b : bool) := if b then 1 else 0.
Definition byte := holdfast_int 0.
Definition word n := holdfast_mk_int 4 (holdfast_nat_to_bits 64 n).
Definition octet n := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Definition read s i := holdfast_int_to_nat 0 (holdfast_Span_Read byte s (word i)).
Definition fields s :=
  [holdfast_int_to_nat 4 (holdfast_Span_Base byte s);
   holdfast_int_to_nat 4 (holdfast_Span_Length byte s);
   bit (holdfast_Span_Tag byte s); bit (holdfast_Span_PermRead byte s);
   bit (holdfast_Span_PermWrite byte s)].

(* Distinct nonzero bytes distinguish selections at different indices. *)
Definition value n mask j :=
  if j <? n then (if Nat.testbit mask j then 12 + j else 0) else 31.
Definition initial n mask :=
  let s := holdfast_mk_span byte (word 40) (word n) true true true holdfast_bs_empty in
  fold_left (fun a i => holdfast_Span_Write byte a (word i) (octet (value n mask i)))
    (seq 0 5) s.

Definition emitted n mask start accept placeholder :=
  let s := initial n mask in
  let answer := holdfast_d15_FilterRangeWithOut s (word start) accept placeholder in
  let post := holdfast_d15_FilterRangeWithOut_post_buf s (word start) accept placeholder in
  let k := holdfast_int_to_nat 4
    (holdfast_d15_FilterRangeWithOut_post_selectedIndex s (word start) accept placeholder) in
  let result :=
    match answer with
    | inl error => [0;bit error] ++ repeat 0 7
    | inr view =>
        let b := holdfast_d2_ByteView_Bytes view in
        [1;0;2 + k] ++ fields b ++ [read b 0]
    end in
  [k;2] ++ fields post ++ result ++ [17;19] ++ map (read post) (seq 0 5).

Definition raw n mask p :=
  match p with 0 => 17 | 1 => 19 | S (S i) => value n mask i end.
Definition span n mask :=
  mkSpan (fun p => N.of_nat (raw n mask p)) 2 40 n true true true.
Definition meta b :=
  [c_cursor b;c_base b;c_length b;bit (c_tag b);bit (c_read b);bit (c_write b)].
Definition model n mask start accept :=
  match c_lending_filter (span n mask) start accept with
  | Some r =>
    let k := match c_selected_index r with OutInit i => i | OutUninit => 99 end in
    let get p := N.to_nat (c_backing r p) in
    [k] ++ meta (c_owner r) ++ [bit (c_is_ok r);bit (c_err r)] ++ meta (c_ok_bytes r)
      ++ [if c_is_ok r then get (c_cursor (c_ok_bytes r)) else 0] ++ map get (seq 0 7)
  | None => []
  end.

Definition store n mask := map (fun p => (p,raw n mask p)) (seq 0 7).
Definition delta n := mkDelta (map (fun p => (p,Init)) (seq 2 n))
  (map (fun p => (p,OwnerOwned)) (8 :: seq 2 n)) [] [].

(* The C driver records the read and write addresses separately.
   The core writes the distinct output slot last on every exit. *)
Definition observed n mask start accept :=
  match LendingResources.run (mkSigma []) 8 4 5 (S (n - start)) 2 start n accept
    (store n mask) (delta n) with
  | Some (v,ex,post,d,eff) =>
      let get p := match store_get p post with Some x => x | None => 99 end in
      let k := get 8 in
      let result :=
        match v,ex with
        | VReturnedView 4 p,ExitReturnedLoan =>
            match eval_cmd (mkSigma []) post d (CReadView v) with
            | Some (VNat b,ExitNormal,_,_,_) => [1;0;p;40 + k;1;1;1;0;b]
            | _ => []
            end
        | VNat 0,ExitResultErr => repeat 0 9
        | _,_ => []
        end in
      [k;2;40;n;1;1;1] ++ result ++ map get (seq 0 7) ++
      [length (eff_reads eff)] ++ eff_reads eff ++ eff_writes eff
  | None => []
  end.

Definition cases :=
  flat_map (fun n =>
    flat_map (fun mask =>
      flat_map (fun i => [(n,mask,i,false); (n,mask,i,true)]) (seq 0 (S n)))
      (seq 0 (2 ^ n))) (seq 0 5).
Definition inputs (f : nat -> nat -> nat -> bool -> list nat) :=
  map (fun '(n,mask,i,a) => [n;mask;i;bit a] ++ f n mask i a) cases.

Theorem executions :
  length cases = 258 /\
  inputs (fun n mask i a => emitted n mask i a (word 97)) = inputs model /\
  inputs (fun n mask i a => emitted n mask i a (word 0)) = inputs model /\
  inputs model = map (firstn 27) lending_rows /\
  inputs observed = lending_rows.
Proof. vm_compute. repeat split; reflexivity. Qed.

End LendingReplay.
