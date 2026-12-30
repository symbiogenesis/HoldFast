(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Lists.List Bool.Bool NArith.NArith Lia.
Require Import packet_caller_words packet_caller_projection.
Import ListNotations.

(* Partial instruction semantics for the [development images](../README.md#protected-packet-histories).
   No interrupts or traps. Code authority, exact representability and the initial
   data root have the same scope as the [independent replay](../toolchain/packet_machine.py).
   Only tagged capability transfers and initialized scalar loads are supported. *)
Module PacketSteps.
Module C := PacketCallerWords.
Module F := C.F.
Module B := C.B.
Import PacketCallerWords.
Local Open Scope N_scope.

Definition host := 0x80008000.
Definition halt := F.base + 132.

Inductive Effect :=
| Register (index tag bits : N)
| Special (index tag bits : N)
| Load (address width tag bits : N)
| Store (address width tag bits : N).

Record Sample := retired { location : N; word : N; effects : list Effect }.

Record Machine := machine {
  pc : N;
  bank : N -> Value;
  memory : B.Stores;
  tags : N -> Value;
  returns : list N;
  stopped : bool
}.

Definition start := machine F.base (regs initial) [] (fun _ => Unknown) [] false.

Definition cursor v :=
  match v with
  | Data _ pos _ _ | Code pos | Sentry pos | Link pos => pos
  | _ => 0
  end.

Definition packed v :=
  match v with
  | Scalar x => x
  | Data lo pos hi perm =>
      PacketCallerProjection.encoded (E.mkCapArg 1 0 lo pos (hi - lo) perm)
  | _ => 29 * 2^59 + (match v with Sentry _ => 1 | Link _ => 2 | _ => 0 end) * 2^55 + cursor v
  end.

Definition valid v :=
  match v with
  | Unknown => false
  | Scalar bits => bits <? 2^64
  | Data lo pos hi perm =>
      let unit := 2^(N.log2 (hi - lo) - 6) in
      (lo <=? pos) && (pos <=? hi) && (lo <? hi) && (hi <=? 2^36) && (pos <? 2^36) &&
      (lo mod unit =? 0) && (hi mod unit =? 0) &&
      existsb (N.eqb perm) [2; 6; 254; 255]
  | _ => cursor v <? 2^36
  end.

Definition replace (m : N -> Value) r v := fun i => if i =? r then v else m i.
Definition tag v := match v with Scalar _ => 0 | _ => 1 end.
Definition Result := option (list Effect * Machine).

Definition jump s next :=
  machine next (bank s) (memory s) (tags s) (returns s) false.

Definition write s next stack' rd v : Result :=
  if valid v then
    if rd =? 0 then Some ([], jump s next)
    else Some ([Register rd (tag v) (packed v)],
         machine next (replace (bank s) rd v) (memory s) (tags s) stack' false)
  else None.

Definition loaded s rd addr width bits v : Result :=
  match write s (pc s + 4) (returns s) rd v with
  | Some (changes, t) => Some (Load addr width (tag v) bits :: changes, t)
  | None => None
  end.

Definition read s rd addr width (tagged : bool) : Result :=
  match B.little_endian (memory s) addr (N.to_nat width) with
  | Some bits =>
      if tagged then
        let v := tags s (addr / 8) in
        if (tag v =? 1) && (packed v =? bits) then loaded s rd addr width bits v else None
      else loaded s rd addr width bits (Scalar (if width =? 4 then signed 32 bits else bits))
  | None => None
  end.

(* An aligned scalar store clears the tag of its whole containing granule.
   The underlying bytes are retained for both scalar and capability loads. *)
Definition store_value s addr width v : Result :=
  let bits := packed v mod 2^(8*width) in
  let saved := match v with Scalar _ => Unknown | _ => v end in
  Some ([Store addr width (tag v) bits],
        machine (pc s + 4) (bank s) (store_bytes (N.to_nat width) addr bits (memory s))
          (replace (tags s) (addr / 8) saved) (returns s) (addr =? host)).

(* The harness confines ordinary traffic to its stack. The
   [callback proof](packet_callback.v#instruction) also considers
   external memory with the same decoder, permission and tag rules. *)
Definition transfer_in (region : N -> N -> bool) s w rd src base_reg : Result :=
  let mode := F.bits w 12 3 in
  let opcode := F.bits w 0 7 in
  let writing := opcode =? 0x23 in
  let tagged := if writing then mode =? 4 else opcode =? 0x0f in
  let width := if tagged then 8 else if mode =? 2 then 4 else if mode =? 3 then 8 else 1 in
  let displacement := if writing then rd + 32 * F.bits w 25 7 else F.bits w 20 12 in
  match base_reg with
  | Data lo pos hi perm =>
      let addr := advance pos (signed 12 displacement) in
      let ordinary := region addr width in
      if (lo <=? addr) && (addr + width <=? hi) && (addr mod width =? 0) &&
         N.testbit perm (if writing then 2 else 1) && (negb tagged || (254 <=? perm)) then
        if writing then
          if valid src && (tag src =? (if tagged then 1 else 0)) &&
             (ordinary || ((addr =? host) && (mode =? 3) && (packed src =? 1)))
          then store_value s addr width src else None
        else if ordinary then read s rd addr width tagged else None
      else None
  | _ => None
  end.

Definition transfer := Eval cbv beta delta [transfer_in] in
  (transfer_in (fun addr width => (stack <=? addr) && (addr + width <=? top))).

Definition bit (b : bool) := if b then 1 else 0.

Definition arithmetic w x y :=
  let form := N.land w 0x707f in
  let immediate := signed 12 (F.bits w 20 12) in
  let shift := F.bits w 20 6 in
  if form =? 0x13 then Scalar (advance x immediate)
  else if form =? 0x1b then Scalar (signed 32 (x + immediate))
  else if form =? 0x3013 then Scalar (bit (x <? immediate))
  else if form =? 0x4013 then Scalar (N.lxor x immediate)
  else if form =? 0x7013 then Scalar (N.land x immediate)
  else if N.land w 0xfc00707f =? 0x1013 then Scalar (N.shiftl x shift mod 2^64)
  else if N.land w 0xfc00707f =? 0x5013 then Scalar (N.shiftr x shift)
  else match y with
  | Scalar n =>
      let binary := N.land w 0xfe00707f in
      if binary =? 0x33 then Scalar (advance x n)
      else if binary =? 0x40000033 then Scalar ((2^64 + x - n) mod 2^64)
      else if binary =? 0x3033 then Scalar (bit (x <? n))
      else if binary =? 0x4033 then Scalar (N.lxor x n)
      else Unknown
  | _ => Unknown
  end.

Definition compute w x y :=
  let unary := N.land w 0xfff0707f in
  let binary := N.land w 0xfe00707f in
  let inc := N.land w 0x707f =? 0x105b in
  let moved := advance (cursor x) (signed 12 (F.bits w 20 12)) in
  match x with
  | Scalar v => if unary =? 0xfe40005b then Scalar 0 else arithmetic w v y
  | Sentry _ | Link _ =>
      if (unary =? 0xfe40005b) || (unary =? 0xfe50005b) then Scalar 1 else Unknown
  | Code pos =>
      if inc then Code moved
      else if unary =? 0xff10005b then Sentry pos else Unknown
  | Data lo pos hi perm =>
      if inc then Data lo moved hi perm
      else if unary =? 0xfea0005b then x
      else if unary =? 0xfe00005b then Scalar perm
      else if unary =? 0xfe20005b then Scalar lo
      else if unary =? 0xfe30005b then Scalar (hi - lo)
      else if unary =? 0xfe40005b then Scalar 1
      else if unary =? 0xfe50005b then Scalar 0
      else if unary =? 0xfef0005b then Scalar pos
      else match y with
      | Scalar n =>
          if binary =? 0x2000005b then Data lo n hi perm
          else if binary =? 0x2200005b then Data lo (advance pos n) hi perm
          else if binary =? 0x1a00005b then Data lo pos hi (N.land perm n)
          else if (binary =? 0x1000005b) && (pos + n <=? hi) then Data pos pos (pos + n) perm
          else Unknown
      | _ => Unknown
      end
  | Unknown => Unknown
  end.

Definition branch s w x y : Result :=
  match x, y with
  | Scalar a, Scalar b =>
      let taken := match F.bits w 12 3 with
        | 0 => Some (a =? b) | 1 => Some (negb (a =? b))
        | 6 => Some (a <? b) | 7 => Some (b <=? a)
        | _ => None end in
      match taken with
      | Some b => Some ([], jump s (if b then F.branch_pc (pc s) w else pc s + 4))
      | None => None
      end
  | _, _ => None
  end.

Definition execute_with (access : Machine -> N -> N -> Value -> Value -> Result) s w : Result :=
  let rd := F.bits w 7 5 in
  let x := bank s (F.bits w 15 5) in
  let y := bank s (F.bits w 20 5) in
  let op := F.bits w 0 7 in
  let next := pc s + 4 in
  let call := fun target => write s target (next :: returns s) 1 (Link next) in
  let assign := write s next (returns s) rd in
  let upper := signed 32 (4096 * F.bits w 12 20) in
  if existsb (N.eqb (N.land w 0x707f)) [0x200f;0x4003;0x2003;0x3003;0x4023;0x23;0x2023;0x3023]
  then access s w rd y x
  else if op =? 0x63 then branch s w x y
  else if op =? 0x6f then
    if rd =? 1 then call (F.jump_pc (pc s) w)
    else if rd =? 0 then Some ([], jump s (F.jump_pc (pc s) w)) else None
  else if w =? 0x700e7 then match x with Sentry target => call target | _ => None end
  else if w =? 0x8067 then
    match x, returns s with
    | Link target, ret :: tail =>
        if target =? ret then Some ([], machine target (bank s) (memory s) (tags s) tail false)
        else None
    | _, _ => None
    end
  else if op =? 0x37 then assign (Scalar upper)
  else if op =? 0x17 then assign (Code (advance (pc s) upper))
  else if w =? 0x03c4805b then
    match x with Code target =>
      if target =? F.base + 136 then Some ([Special 28 1 (packed x)], jump s next) else None
    | _ => None end
  else assign (compute w x y).

Definition execute := Eval cbv beta delta [execute_with] in (execute_with transfer).

Definition fetch (text : list N) addr :=
  if (F.base <=? addr) && F.aligned addr
  then nth_error text (N.to_nat ((addr - F.base) / 4)) else None.

(* The transcript is an output. No PC, register, load or jump is supplied
   by the witness. Stop at each boundary before executing its instruction. *)
Fixpoint run text stop fuel s : option (list Sample * Machine) :=
  if pc s =? stop then Some ([], s)
  else match fuel with
  | O => None
  | S n =>
      if stopped s then None else
      match fetch text (pc s) with
      | None => None
      | Some w =>
          match execute s w with
          | Some (changes, next) =>
              match run text stop n next with
              | Some (tail, final) => Some (retired (pc s) w changes :: tail, final)
              | None => None
              end
          | None => None
          end
      end
  end.

Inductive Steps text : Machine -> list Sample -> Machine -> Prop :=
| Done s : Steps text s [] s
| More s w changes t tail final :
    stopped s = false ->
    fetch text (pc s) = Some w ->
    execute s w = Some (changes, t) ->
    Steps text t tail final ->
    Steps text s (retired (pc s) w changes :: tail) final.

Theorem sound text stop fuel s rows final :
  run text stop fuel s = Some (rows, final) ->
  Steps text s rows final /\ pc final = stop.
Proof.
  revert s rows final. induction fuel as [|n ih]; intros s rows final ok;
    cbn [run] in ok; destruct (N.eqb_spec (pc s) stop) as [same|away];
    try (injection ok as <- <-; split; [constructor |exact same]); try discriminate.
  destruct (stopped s) eqn:running; [discriminate|].
  destruct (fetch text (pc s)) as [w|] eqn:word_at; [|discriminate].
  destruct (execute s w) as [[changes next]|] eqn:step; [|discriminate].
  destruct (run text stop n next) as [[tail end_state]|] eqn:rest; [|discriminate].
  injection ok as <- <-. destruct (ih _ _ _ rest) as [path reached].
  split; [econstructor; eauto |exact reached].
Qed.

Theorem compose text s first t last u :
  Steps text s first t -> Steps text t last u -> Steps text s (first ++ last) u.
Proof. intros a b. induction a; [exact b |simpl; econstructor; eauto]. Qed.

End PacketSteps.
