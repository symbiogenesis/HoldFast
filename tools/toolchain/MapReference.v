(* SPDX-License-Identifier: Apache-2.0 *)
(* Handwritten client for the [map comparison](../../docs/tooling/map-replay.md).
   The provider is the only package dependency. *)
Require Import MapKernel Provider.

Definition one : mnat := ms mz.
Definition two : mnat := ms one.
Definition four : mnat := ms (ms two).
Definition five : mnat := ms four.
Definition eight : mnat := ms (ms (ms five)).
Definition nine : mnat := ms eight.
Definition twelve : mnat := ms (ms (ms nine)).
Definition thirteen : mnat := ms twelve.
Definition seventeen : mnat := ms (ms (ms (ms thirteen))).
Definition day : mnat := ms (ms (ms (ms (ms (ms (ms seventeen)))))).

Definition inside (start stop hour : mnat) : mbool :=
  holdfast_and (mleb start hour) (mltb hour stop).
Definition valid (m : Provider_Map mnat) (h : mnat) : mbool :=
  mltb h (Provider_Map_Size mnat m).
Definition am (s h : mnat) : mbool := holdfast_not (inside s (madd s four) h).
Definition pm (s h : mnat) : mbool := holdfast_not (inside (madd s five) (madd s nine) h).
Definition off_shift (m : Provider_Map mnat) (s h : mnat) : mbool :=
  holdfast_and (holdfast_and (valid m h) (am s h)) (pm s h).
Definition early (m : Provider_Map mnat) (s a : mnat) : Provider_Map mnat :=
  Provider_Fill mnat m s (madd s four) a.
Definition assign (m : Provider_Map mnat) (s a b : mnat) : Provider_Map mnat :=
  Provider_Fill mnat (early m s a) (madd s five) (madd s nine) b.

Definition handwritten_frame (m : Provider_Map mnat) (s a b h : mnat)
  (p : same mbool (off_shift m s h) yes) :
  same mnat (Provider_Read mnat (assign m s a b) h) (Provider_Read mnat m h) :=
  let both : same mbool (holdfast_and (valid m h) (am s h)) yes :=
    holdfast_and_left (holdfast_and (valid m h) (am s h)) (pm s h) p in
  let bound : same mbool (valid m h) yes := holdfast_and_left (valid m h) (am s h) both in
  same_trans mnat (Provider_Read mnat (assign m s a b) h)
    (Provider_Read mnat (early m s a) h) (Provider_Read mnat m h)
    (Provider_ReadOutside mnat (early m s a) (madd s five) (madd s nine) b h
      bound (holdfast_and_right (holdfast_and (valid m h) (am s h)) (pm s h) p))
    (Provider_ReadOutside mnat m s (madd s four) a h
      bound (holdfast_and_right (valid m h) (am s h) both)).

Definition tuesday : Provider_Map mnat := assign (Provider_Repeat mnat day mz) eight one two.
Definition first : same mnat (Provider_Read mnat tuesday eight) one := same_refl mnat one.
Definition gap : same mnat (Provider_Read mnat tuesday twelve) mz := same_refl mnat mz.
Definition second : same mnat (Provider_Read mnat tuesday thirteen) two := same_refl mnat two.
Definition after : same mnat (Provider_Read mnat tuesday seventeen) mz := same_refl mnat mz.

Definition alternate : Provider_Map mnat := assign (Provider_Repeat mnat day five) two one four.
Definition before_second : same mnat (Provider_Read mnat alternate (ms five)) five := same_refl mnat five.
Definition at_second : same mnat (Provider_Read mnat alternate (ms (ms five))) four := same_refl mnat four.
