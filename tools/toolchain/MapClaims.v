(* SPDX-License-Identifier: Apache-2.0 *)
(* Independent propositions for the [map replay](../../docs/tooling/map-replay.md).
   Consume the generated proofs at these types, including each boundary. *)
Require Import MapKernel Provider Roster MapReference.

Definition size_law :
  forall (A : Type) (m : Provider_Map A) (s e : mnat) (x : A),
    same mnat (Provider_Map_Size A (Provider_Fill A m s e x)) (Provider_Map_Size A m)
  := Provider_SizePreserved.
Definition fill_hit :
  forall (A : Type) (m : Provider_Map A) (s e : mnat) (x : A) (k : mnat),
    same mbool (mltb k (Provider_Map_Size A m)) yes ->
    same mbool (inside s e k) yes ->
    same A (Provider_Read A (Provider_Fill A m s e x) k) x
  := Provider_ReadInside.
Definition fill_frame :
  forall (A : Type) (m : Provider_Map A) (s e : mnat) (x : A) (k : mnat),
    same mbool (mltb k (Provider_Map_Size A m)) yes ->
    same mbool (holdfast_not (inside s e k)) yes ->
    same A (Provider_Read A (Provider_Fill A m s e x) k) (Provider_Read A m k)
  := Provider_ReadOutside.
Definition set_hit :
  forall (A : Type) (m : Provider_Map A) (k : mnat) (x : A),
    same mbool (mltb k (Provider_Map_Size A m)) yes ->
    same A (Provider_Read A (Provider_Set A m k x) k) x
  := Provider_ReadSet.
Definition set_frame :
  forall (A : Type) (m : Provider_Map A) (k : mnat) (x : A) (j : mnat),
    same mbool (mltb k (Provider_Map_Size A m)) yes ->
    same mbool (mltb j (Provider_Map_Size A m)) yes ->
    same mbool (holdfast_not (meqb j k)) yes ->
    same A (Provider_Read A (Provider_Set A m k x) j) (Provider_Read A m j)
  := Provider_ReadOther.

Definition match_frame :
  forall (m : Provider_Map mnat) (s a b h : mnat),
    same mbool (off_shift m s h) yes ->
    same mnat (Provider_Read mnat (assign m s a b) h) (Provider_Read mnat m h)
  := Roster_OtherShiftsUnchanged.
Definition match_first : same mnat (Provider_Read mnat tuesday eight) one :=
  Roster_ShiftBoundaries mt.
Definition match_gap : same mnat (Provider_Read mnat tuesday twelve) mz :=
  Roster_ShiftBoundaries_ensures_1 mt.
Definition match_second : same mnat (Provider_Read mnat tuesday thirteen) two :=
  Roster_ShiftBoundaries_ensures_2 mt.
Definition match_after : same mnat (Provider_Read mnat tuesday seventeen) mz :=
  Roster_ShiftBoundaries_ensures_3 mt.

Definition check_before :
  same mnat (Provider_Read mnat (Roster_AssignDay (Provider_Repeat mnat day five) two one four) (ms five)) five :=
  Roster_OtherShiftsUnchanged (Provider_Repeat mnat day five) two one four (ms five) (same_refl mbool yes).
Definition check_start :
  same mnat (Provider_Read mnat (Roster_AssignDay (Provider_Repeat mnat day five) two one four) (ms (ms five))) four :=
  same_refl mnat four.
