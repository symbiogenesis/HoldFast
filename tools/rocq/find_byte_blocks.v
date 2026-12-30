(* SPDX-License-Identifier: Apache-2.0 *)
(* Partial block semantics of the [AArch64 leaf](../toolchain/find_byte.S).
   Each supported basic block has a single encoding. Keep the unconsumed
   suffix at x5. The caller supplies length, valid address arithmetic and
   normalized arguments. The independent [word replay](../toolchain/find_byte_image.py#execute)
   checks register effects inside each block on the native workload. *)
From Stdlib Require Import Lists.List Arith.PeanoNat NArith.NArith Bool.Bool Lia.
Require Import find_byte.
Import ListNotations FindByte.
Module SearchBlocks.

Definition body : list N := [
  0xd2800005; 0xd2800026; 0xf100047f; 0x540002e0;
  0xf100087f; 0x54000068; 0xb5000084; 0xb4000263;
  0xd2800006; 0x14000018; 0xd2800046; 0x4e010c40;
  0xcb050027; 0xf10080ff; 0x54000183;
  0x8b050007; 0xad4008e1; 0x910010c6; 0x6e208c21; 0x6e208c42;
  0x4ea21c21; 0x6e30a821; 0x0e013c27; 0x35000067;
  0x910080a5; 0x17fffff3;
  0xeb0100bf; 0x540000c2; 0x38656807; 0x6b0200ff; 0x54000060;
  0x910004a5; 0x17fffffa;
  0xaa0503e0; 0xaa0603e1; 0xd65f03c0
]%N.

Record Return := ret {
  x0 : nat;
  x1 : nat;
  loads : list (nat * nat);
  retired : nat
}.

Definition before n log r :=
  ret (x0 r) (x1 r) (log ++ loads r) (n + retired r).

(* PCs are four-byte word indices. The identity of the pair at PC 16
   includes the element width, both registers and base. In the hit arm
   the whole block stays in the suffix for the scalar loop. *)
Fixpoint visit fuel pc k pos tag xs : option Return :=
  match fuel with
  | 0 => None
  | S n =>
    let resume := fun cost log next p t ys =>
      option_map (before cost log) (visit n next k p t ys) in
    match pc with
    | 12 => if length xs <? 32 then resume 3 [] 26 pos tag xs
            else if probe k (firstn 32 xs)
                 then resume 12 [(pos,32)] 26 pos (tag+4) xs
                 else resume 14 [(pos,32)] 12 (pos+32) (tag+4) (skipn 32 xs)
    | 26 => match xs with
            | [] => Some (ret pos tag [] 5)
            | x::tail => if x =? k then Some (ret pos tag [(pos,1)] 8)
                         else resume 7 [(pos,1)] 26 (S pos) tag tail
            end
    | _ => None
    end
  end.

Definition matches tag r out :=
  x0 out = index r /\ x1 out = tag + 4 * blocks r /\ loads out = reads r.

Theorem scalar_loop fuel k xs pos tag :
  length xs < fuel -> exists out, visit fuel 26 k pos tag xs = Some out /\
    matches tag (scalar k pos xs) out /\ retired out <= 7 * length xs + 5.
Proof.
  revert fuel pos. induction xs as [|x xs IH]; intros [|n] pos F; try lia.
  - eexists. split; [reflexivity|]. unfold matches. cbn. repeat split; lia.
  - cbn [length] in F. cbn [visit scalar]. destruct (x =? k).
    + eexists. split; [reflexivity|]. unfold matches. cbn. repeat split; lia.
    + destruct (IH n (S pos) ltac:(lia)) as [r [R [[A [B C]] T]]].
      rewrite R. eexists. split; [reflexivity|]. unfold matches.
      cbn [record_read before x0 x1 loads retired index blocks reads length app].
      rewrite A,B,C. repeat split; lia.
Qed.

Theorem vector_loop fuel k xs pos tag :
  length xs + 1 < fuel ->
  exists r out, vector (fuel-1) k pos xs = Some r /\ visit fuel 12 k pos tag xs = Some out /\
    matches tag r out /\ retired out <= 7 * length xs + 17.
Proof.
  revert xs pos tag. induction fuel as [|[|n] IH]; intros xs pos tag F; try lia.
  replace (S (S n) - 1) with (S n) by lia.
  cbn [vector]. remember (S n) as m. cbn [visit]. subst m.
  destruct (length xs <? 32) eqn:L.
  - destruct (scalar_loop (S n) k xs pos tag ltac:(lia)) as [o [E [H T]]].
    rewrite E. do 2 eexists. split; [reflexivity|]. split; [reflexivity|].
    split; [exact H|]. cbn [retired before]. lia.
  - apply Nat.ltb_ge in L. destruct (probe k (firstn 32 xs)).
    + destruct (scalar_loop (S n) k xs pos (tag+4) ltac:(lia)) as [o [E [[A [B C]] T]]].
      rewrite E. do 2 eexists. split; [reflexivity|]. split; [reflexivity|].
      unfold matches. cbn [record_read before x0 x1 loads retired index blocks reads app].
      rewrite A,B,C. repeat split; lia.
    + pose proof (length_skipn 32 xs) as Len.
      destruct (IH (skipn 32 xs) (pos+32) (tag+4) ltac:(lia)) as [r [o [V [E [[A [B C]] T]]]]].
      replace (S n - 1) with n in V by lia.
      rewrite V,E. do 2 eexists. split; [reflexivity|]. split; [reflexivity|].
      unfold matches. cbn [record_read before x0 x1 loads retired index blocks reads app].
      rewrite A,B,C. repeat split; lia.
Qed.

Definition invoke code request (feature : bool) k xs :=
  if list_eq_dec N.eq_dec code body then
    let enter := fun cost pc tag =>
      option_map (before cost []) (visit (S (S (length xs))) pc k 0 tag xs) in
    if request =? 1 then enter 4 26 1 else
    if 2 <? request then Some (ret 0 0 [] 11) else
    if feature then enter 9 12 2 else
    if request =? 0 then enter 8 26 1 else Some (ret 0 0 [] 13)
  else None.

Theorem simulation code request feature k xs :
  code = body ->
  exists out, invoke code request feature k xs = Some out /\
    (match run request feature k xs with
     | Some r => matches (route request feature) r out
     | None => x0 out = 0 /\ x1 out = 0 /\ loads out = []
     end) /\ retired out <= 7 * length xs + 26.
Proof.
  intro E. subst. unfold invoke. destruct (list_eq_dec _ _ _); [|contradiction].
  pose proof (scalar_loop (S (S (length xs))) k xs 0 1 ltac:(lia)) as [s [R [H T]]].
  pose proof (vector_loop (S (S (length xs))) k xs 0 2 ltac:(lia)) as [v [o [V [A [B C]]]]].
  replace (S (S (length xs)) - 1) with (S (length xs)) in V by lia.
  unfold run, route.
  destruct (request =? 1); [rewrite R|destruct (2 <? request)];
    try (eexists; split; [reflexivity|]; split; [exact H|cbn [before retired]; lia]).
  - eexists. split; [reflexivity|]. cbn [x0 x1 loads retired]. intuition lia.
  - destruct feature.
    + rewrite A,V. eexists. split; [reflexivity|]. split; [exact B|]. cbn [before retired]. lia.
    + destruct (request =? 0).
      * rewrite R. eexists. split; [reflexivity|]. split; [exact H|]. cbn [before retired]. lia.
      * eexists. split; [reflexivity|]. cbn [x0 x1 loads retired]. intuition lia.
Qed.

Theorem encoded_limit limit size tag r out :
  size < limit -> 2 < limit -> tag <= 2 -> 32 * blocks r <= size ->
  matches tag r out -> x1 out < limit.
Proof. unfold matches. intros. lia. Qed.

Theorem changed_image code request feature k xs :
  code <> body -> invoke code request feature k xs = None.
Proof. intro H. unfold invoke. destruct (list_eq_dec _ _ _); congruence. Qed.

End SearchBlocks.
