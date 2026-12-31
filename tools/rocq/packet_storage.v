(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool NArith.NArith Lia.
Require Import packet_steps packet_capability_bits.
Import ListNotations.

(* Retain [word semantics](packet_steps.v#execute), but keep no semantic
   values between instructions. A malformed or unsupported encoding is
   unavailable, just like an uninitialized slot in the partial evaluator.
   Untouched bit patterns, even malformed ones, stay in the stored state. *)
Module PacketStorage.
Import PacketSteps.
Module Bits := PacketCapabilityBits.
Local Open Scope N_scope.

Definition Word := option (bool * N).
Record State := state {
  address : N;
  registers : N -> Word;
  bytes : B.Stores;
  marks : N -> bool;
  links : list N;
  halted : bool
}.

Definition value flag bits :=
  match Bits.checked (bit flag) bits with
  | Some v => v
  | None => C.Unknown
  end.

Definition operand (slot : Word) :=
  match slot with Some (flag, bits) => value flag bits | None => C.Unknown end.

Definition saved m (marked : bool) g :=
  if marked then
    match B.little_endian m (8*g) 8 with
    | Some bits => value true bits
    | None => C.Unknown
    end
  else C.Unknown.

Definition expand p :=
  machine (address p) (fun r => operand (registers p r)) (bytes p)
    (fun g => saved (bytes p) (marks p g) g) (links p) (halted p).

Definition update_word r (slot : Word) e :=
  match e with
  | Register i flag bits => if r =? i then Some (flag =? 1, bits) else slot
  | _ => slot
  end.

Definition update_mark g (marked : bool) e :=
  match e with
  | Store addr _ flag _ => if g =? addr / 8 then flag =? 1 else marked
  | _ => marked
  end.

Definition commit p changes t :=
  state (pc t) (fun r => fold_left (update_word r) changes (registers p r))
    (memory t) (fun g => fold_left (update_mark g) changes (marks p g))
    (returns t) (stopped t).

Definition step p w :=
  match execute (expand p) w with
  | Some (changes, t) => Some (changes, commit p changes t)
  | None => None
  end.

Record Represents p s : Prop := {
  at_pc : address p = pc s;
  at_register : forall r, bank (expand p) r = bank s r;
  at_memory : bytes p = memory s;
  at_granule : forall g, tags (expand p) g = tags s g;
  at_stack : links p = returns s;
  at_halt : halted p = stopped s
}.

Lemma decodes v : valid v = true -> value (tag v =? 1) (packed v) = v.
Proof.
  intro ok. unfold value.
  replace (bit (tag v =? 1)) with (tag v) by (destruct v; reflexivity).
  now rewrite (proj2 (Bits.exact_encoding _ _ v) ltac:(auto)).
Qed.

(* The only remembered information outside the byte history is one
   Boolean per eight bytes. In particular scalar writes of the very
   same bytes must still clear this bit. *)
Theorem save addr v m :
  valid v = true -> tag v = 1 -> addr mod 8 = 0 ->
  saved (C.store_bytes 8 addr (packed v mod 2^64) m) true (addr/8) = v.
Proof.
  intros ok tagged aligned. unfold saved.
  pose proof (PacketBlock.packed_fits v ok) as fits.
  replace (8*(addr/8)) with addr by (pose proof (N.div_mod addr 8 ltac:(lia)); lia).
  rewrite (N.mod_small _ _ fits), PacketBlock.round_bytes by exact fits.
  pose proof (decodes v ok) as h. rewrite tagged in h. exact h.
Qed.

Definition fits addr width :=
  (width = 1 \/ width = 4 \/ width = 8) /\ addr mod width = 0.

Theorem other_granule addr width bits m g marked :
  fits addr width -> g <> addr/8 ->
  saved (C.store_bytes (N.to_nat width) addr bits m) marked g = saved m marked g.
Proof.
  intros [sizes aligned] away. unfold saved. destruct marked; [|reflexivity].
  apply (f_equal (fun b => match b with Some word => value true word | None => C.Unknown end)).
  apply PacketBlock.read_frame. intros q inside. apply PacketBlock.frame.
  rewrite N2Nat.id. change (8*g <= q < 8*g + 8) in inside.
  pose proof (N.div_mod addr width ltac:(lia)).
  pose proof (N.div_mod addr 8 ltac:(lia)).
  pose proof (N.mod_lt addr 8 ltac:(lia)).
  remember (addr/8) as k. clear Heqk.
  remember (addr mod 8) as offset. clear Heqoffset.
  destruct sizes as [-> | [-> | ->]]; lia.
Qed.

Definition faithful p (result : Result) :=
  forall changes t, result = Some (changes, t) -> Represents (commit p changes t) t.

Lemma refused p : faithful p None.
Proof. intros changes t. discriminate. Qed.

Lemma writing p next stack rd v : faithful p (write (expand p) next stack rd v).
Proof.
  unfold write. destruct (valid v) eqn:ok; [|apply refused].
  destruct (rd =? 0); intros changes t eq; injection eq as <- <-; constructor; try reflexivity.
  intro r. cbn [expand commit bank registers fold_left update_word]. unfold replace.
  destruct (r =? rd); [apply decodes; exact ok|reflexivity].
Qed.

Lemma loading p rd addr width bits v : faithful p (loaded (expand p) rd addr width bits v).
Proof.
  unfold loaded.
  pose proof (writing p (pc (expand p) + 4) (returns (expand p)) rd v) as h.
  destruct (write _ _ _ _ _) as [[changes t]|]; [|apply refused].
  intros es u eq. injection eq as <- <-. exact (h _ _ eq_refl).
Qed.

Lemma reading p rd addr width tagged : faithful p (read (expand p) rd addr width tagged).
Proof.
  unfold read. destruct (B.little_endian _ _ _); [|apply refused].
  destruct tagged; [destruct (_ && _)|]; first [apply refused | apply loading].
Qed.

Lemma storing p addr width v :
  fits addr width -> valid v = true -> (tag v = 1 -> width = 8) ->
  faithful p (store_value (expand p) addr width v).
Proof.
  intros aligned ok full es t eq. unfold store_value in eq.
  injection eq as <- <-. constructor; try reflexivity. intro g.
  cbn [expand commit tags marks memory bytes fold_left update_mark]. unfold replace.
  destruct (N.eqb_spec g (addr/8)) as [->|away].
  - destruct (N.eq_dec (tag v) 1) as [tagged|scalar].
    + specialize (full tagged). subst width. destruct aligned as [_ boundary].
      replace (match v with C.Scalar _ => C.Unknown | _ => v end) with v
        by (destruct v; reflexivity || discriminate).
      change (saved (C.store_bytes 8 addr (packed v mod 2^64) (bytes p)) (tag v =? 1) (addr/8) = v).
      rewrite tagged. now apply save.
    + destruct v; reflexivity || contradiction.
  - now apply other_granule.
Qed.

Lemma accessing p w rd src base : faithful p (transfer (expand p) w rd src base).
Proof.
  unfold transfer. destruct base; try apply refused. cbv zeta.
  destruct (_ && _) eqn:checked; [|apply refused].
  rewrite !andb_true_iff, N.eqb_eq in checked.
  destruct checked as [[[_ align] _] _].
  destruct (F.bits w 0 7 =? 0x23).
  - destruct (_ && _) eqn:passed; [|apply refused].
    rewrite !andb_true_iff, N.eqb_eq in passed. destruct passed as [[ok kind] _].
    apply storing; [split; [|exact align]|assumption|].
    + repeat match goal with |- (if ?b then _ else _) = _ \/ _ => destruct b end; auto.
    + destruct (F.bits w 12 3 =? 4); [reflexivity|congruence].
  - destruct (_ && _); [apply reading|apply refused].
Qed.

Lemma branching p w x y : faithful p (branch (expand p) w x y).
Proof.
  unfold branch. destruct x, y; try apply refused.
  match goal with |- faithful _ (match ?b with Some _ => _ | _ => _ end) => destruct b end;
    [|apply refused]. intros es t eq. injection eq as <- <-. constructor; reflexivity.
Qed.

Lemma special p next bits : faithful p (Some ([Special 28 1 bits], jump (expand p) next)).
Proof. intros es t eq. injection eq as <- <-. constructor; reflexivity. Qed.

Theorem instruction p w : faithful p (execute (expand p) w).
Proof.
  unfold execute. cbv zeta.
  destruct (existsb _ _); [apply accessing|].
  destruct (F.bits w 0 7 =? 0x63); [apply branching|].
  destruct (F.bits w 0 7 =? 0x6f).
  - destruct (F.bits w 7 5 =? 1); [apply writing|].
    destruct (F.bits w 7 5 =? 0); [|apply refused].
    intros es t eq. injection eq as <- <-. constructor; reflexivity.
  - destruct (w =? 0x700e7).
    + destruct (bank (expand p) _); first [apply refused|apply writing].
    + destruct (w =? 0x8067).
      * destruct (bank (expand p) _); try apply refused.
        destruct (returns _); [apply refused|]. destruct (_ =? _); [|apply refused].
        intros es t eq. injection eq as <- <-. constructor; reflexivity.
      * destruct (F.bits w 0 7 =? 0x37); [apply writing|].
        destruct (F.bits w 0 7 =? 0x17); [apply writing|].
        destruct (w =? 0x03c4805b); [|apply writing].
        destruct (bank (expand p) _); try apply refused. destruct (_ =? _); [|apply refused].
        apply special.
Qed.

End PacketStorage.
