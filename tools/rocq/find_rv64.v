(* SPDX-License-Identifier: Apache-2.0 *)
(* [Scalar search](../../docs/language/systems-profile.md#cheri-risc-v-search-replay).
   Partial word semantics for ordinary, immutable memory. A readable
   capability is represented by its offset x10 and remaining suffix.
   Assume an intact return link, representable increments and no wrap. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Lia.
Require Import find_byte.
Import ListNotations FindByte.
Module SearchRV64.

Definition body : list N := [
  0x00200293; 0x0256f663; 0x00000713;
  0x00b70c63; 0x00054283; 0x00c28863; 0x0015155b; 0x00170713; 0xfedff06f;
  0x00070513; 0x00100593; 0x00008067;
  0x00000513; 0x00000593; 0x00008067
]%N.

Record Return := done { value : nat; route_id : nat; loads : list (nat * nat) }.
Definition loaded off r := done (value r) (route_id r) ((off,1) :: loads r).
Definition observe r := done (index r) 1 (reads r).
Definition refusal := done 0 0 [].

(* PC counts 32-bit words from entry. Unrecognized instructions, an
   out-of-bounds access and an exhausted budget all fail closed. *)
Fixpoint exec (code : list N) fuel pc x5 x10 x11 x12 x13 x14 (xs : list nat) : option Return :=
  match fuel with
  | 0 => None
  | S f =>
    let go := exec code f in
    if N.eqb (nth pc code 0%N) (nth pc body 0%N) then
    match pc with
    | 0 => go (S pc) 2 x10 x11 x12 x13 x14 xs
    | 1 => go (if x13 <? x5 then S pc else pc+11) x5 x10 x11 x12 x13 x14 xs
    | 2 => go (S pc) x5 x10 x11 x12 x13 0 xs
    | 3 => go (if x14 =? x11 then pc+6 else S pc) x5 x10 x11 x12 x13 x14 xs
    | 4 =>
      match xs with
      | [] => None
      | b :: _ => option_map (loaded x10) (go (S pc) b x10 x11 x12 x13 x14 xs)
      end
    | 5 => go (if x5 =? x12 then pc+4 else S pc) x5 x10 x11 x12 x13 x14 xs
    | 6 => go (S pc) x5 (S x10) x11 x12 x13 x14 (tl xs)
    | 7 => go (S pc) x5 x10 x11 x12 x13 (S x14) xs
    | 8 => go (pc-5) x5 x10 x11 x12 x13 x14 xs
    | 9 => go (S pc) x5 x14 x11 x12 x13 x14 xs
    | 10 => go (S pc) x5 x10 1 x12 x13 x14 xs
    | 11 | 14 => Some (done x10 x11 [])
    | 12 => go (S pc) x5 0 x11 x12 x13 x14 xs
    | 13 => go (S pc) x5 x10 0 x12 x13 x14 xs
    | _ => None
    end else None
  end.

(* Keep the remaining fuel abstract to avoid exploring both sides of
   a symbolic branch during kernel conversion. *)
Lemma guard f tmp pos len k mode xs :
  exec body (S f) 3 tmp pos len k mode pos xs =
  exec body f (if pos =? len then 9 else 4) tmp pos len k mode pos xs.
Proof. reflexivity. Qed.

Lemma compare_byte f tmp pos len k mode b xs :
  exec body (S (S f)) 4 tmp pos len k mode pos (b :: xs) =
  option_map (loaded pos) (exec body f (if b =? k then 9 else 6)
    b pos len k mode pos (b :: xs)).
Proof. reflexivity. Qed.

Lemma advance_cursor f b pos len k mode xs :
  exec body (S (S (S f))) 6 b pos len k mode pos (b :: xs) =
  exec body f 3 b (S pos) len k mode (S pos) xs.
Proof. reflexivity. Qed.

Lemma loop xs k mode pos tmp :
  exec body (4 + 6 * length xs) 3 tmp pos (pos + length xs) k mode pos xs =
  Some (observe (scalar k pos xs)).
Proof.
  revert pos tmp. induction xs as [|b xs IH]; intros pos tmp.
  - cbn [length]. rewrite (Nat.add_0_r pos).
    cbn [Nat.add]. rewrite guard, Nat.eqb_refl. reflexivity.
  - cbn [length].
    replace (4 + 6 * S (length xs)) with (6 + (4 + 6 * length xs)) by lia.
    assert (C : (pos =? pos + S (length xs)) = false) by (apply Nat.eqb_neq; lia).
    cbn [Nat.add]. rewrite guard, C, compare_byte.
    cbn [scalar].
    destruct (b =? k) eqn:B.
    + reflexivity.
    + rewrite advance_cursor.
      replace (pos + S (length xs)) with (S pos + length xs) by lia.
      cbn [Nat.add] in IH. rewrite IH. reflexivity.
Qed.

Definition start code mode k xs :=
  exec code (6 * length xs + 7) 0 0 0 (length xs) k mode 0 xs.

Theorem simulation code mode k xs :
  code = body -> start code mode k xs =
    Some (match run mode false k xs with Some r => observe r | None => refusal end).
Proof.
  intros ->. unfold start.
  replace (6 * length xs + 7) with (3 + (4 + 6 * length xs)) by lia.
  destruct mode as [|[|m]].
  - exact (loop xs k 0 0 2).
  - exact (loop xs k 1 0 2).
  - replace (3 + (4 + 6 * length xs)) with (7 + 6 * length xs) by lia.
    destruct m; reflexivity.
Qed.

Theorem bounded code mode k xs limit base :
  code = body -> mode <= 1 -> base + length xs <= limit ->
  exists r, start code mode k xs = Some r /\ value r = first k xs /\ route_id r = 1 /\
    traffic (loads r) <= length xs /\
    (forall p w, In (p,w) (loads r) -> w <= length xs - p /\ base + p + w <= limit).
Proof.
  intros E M B. rewrite simulation by exact E.
  assert (R : run mode false k xs = Some (scalar k 0 xs))
    by (destruct mode as [|[|m]]; [reflexivity|reflexivity|lia]).
  rewrite R. exists (observe (scalar k 0 xs)).
  pose proof (scalar_run k xs 0) as [I [_ [A T]]].
  split; [reflexivity|]. split; [exact I|]. split; [reflexivity|]. split; [exact T|].
  intros p w H. pose proof (address _ _ _ _ _ _ _ B A H) as [_ [_ Hbound]]. exact Hbound.
Qed.

Theorem denied code mode k xs : code = body -> 2 <= mode ->
  start code mode k xs = Some refusal.
Proof.
  intros E M. rewrite simulation by exact E.
  destruct mode as [|[|[|m]]]; try lia; reflexivity.
Qed.

End SearchRV64.
