(* SPDX-License-Identifier: Apache-2.0 *)
(* Independent reading of the [erased executable syntax](../toolchain/native_stage0_ir.py)
   used by the [two Stage 0 clients](../../docs/extensions/unified-source-contract.md#stage-0-ordered-accesses).
   Syntax retains variable and callee names. Only this reader chooses registers,
   expands loops, resolves slices and places effectful operands in evaluation order. *)
From Stdlib Require Import Strings.String Lists.List NArith.NArith Arith.PeanoNat.
Require Import native_stage0_ir native_stage0_frames native_stage0_trace.
Import NativeStage0IR ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Open Scope bool_scope.

Module StageProjection.

Inductive term :=
| Var (name : string)
| Literal (value : N)
| Boolean (value : bool)
| UnitValue
| Field (owner : term) (name : string)
| Unary (op : string) (arg : term)
| Binary (op : string) (a b : term)
| Short (op : string) (a b : term)
| Intrinsic (name : string) (target : term) (args : list term)
| Construct (name : string) (args : list term)
| Tag (name : string)
| Test (value : term) (name : string)
| Borrow (mode : string) (arg : term)
| Call (name : string) (args : list term)
| Disjoint (owner : term) (args : list term)
| Narrow (owner : term) (args : list term)
| Attenuate (owner : term) (rd wr : bool)
| ReadAt (owner index : term)
| WriteAt (owner index value : term)
| Clear (owner : term) (args : list term)
| Copy (owner : term) (args : list term)
| Assign (name : string) (slot : nat) (value : term)
| Move (name : string) (slot : nat) (value : term)
| Spill (name : string) (slot : nat)
| Update (place : string) (value : term)
| Evaluate (value : term)
| Block (body : list term)
| Skip
| Branch (guard yes no : term)
| Loop (iter : string) (start stop body : term)
| Return (value : term)
| Fail (value : term)
| Cases (value : term) (arms : list term)
| Arm (name : string) (binders : list (option string)) (body : term).

Record formal := Param {
  identifier : string;
  passing : string;
  category : string;
  kind : SlotKind
}.

Record source := Frame {
  name : string;
  inputs : list formal;
  output_type : string;
  layout : list (string * SlotKind);
  body : term
}.

Local Notation "'do' x <- a ; b" :=
  (match a with Some x => b | None => None end)
  (at level 200, x pattern, a at level 100, b at level 200, right associativity).

Fixpoint position (x : string) (xs : list string) :=
  match xs with
  | [] => None
  | y :: ys => if String.eqb x y then Some 0 else option_map S (position x ys)
  end.

Definition packet_names := ["ComputePacketChecksum"; "CopyPacketToDst"].
Definition scalar_calls :=
  ["CanTransitionSlot"; "StepSlotTransition"; "DecodeSlotState"; "RingOccupancy"; "LowByte";
   "SlotIndex"; "PayloadLimit"; "SlotStateCode"; "UsizeToU32"].
Definition service_names := scalar_calls ++
  ["ReadU32"; "WriteU32"; "WriteSlotStateBytes"; "HasLiveRequestId"; "CanSubmit"; "CanTake";
   "CopyStagedPrefix"; "Submit"; "Take"; "InitGeneration"].

(* The [packet](../../examples/first_slice.hf) and
   [copy service](../../examples/copy_service.hf) define the two reviewed
   interfaces. Keep parameter order and result types through decoding.
   The scalar names below are the runtime spellings in schema 2. *)
Definition contract (fn : string) : list formal * string :=
  let val x t := Param x "byval" t SlotInt in
  let ref x t := Param x "ref" t SlotInt in
  let read x := Param x "in" "Span" SlotCap in
  let write x := Param x "ref" "Span" SlotCap in
  let ring := Param "ring" "in" "RingHeader" SlotInt in
  let counts := [val "produced" "u32"; val "consumed" "u32"] in
  let change := [val "current" "SlotState"; val "next" "SlotState"; val "readers" "u32"] in
  let gen := val "generation" "u32" in
  let id := val "requestId" "u32" in
  let op := val "op" "u32" in
  let size x := val x "usize" in
  let byte x := val x "u8" in
  match fn with
  | "WritePacket8" => (write "pkt" :: map byte ["b0";"b1";"b2";"b3";"b4";"b5";"b6";"b7"], "Unit")
  | "PrepareSliceHeader" => ([write "dst"], "Span")
  | "ComputePacketChecksum" => ([read "pkt"; byte "rawLen"; size "payloadLen"], "u8")
  | "CopyPacketToDst" => ([write "dst"; read "pkt"; size "payloadLen"], "Unit")
  | "PrepareAndValidatePacket" => ([write "dst"; read "pkt"], "Result")
  | "CanTransitionSlot" => (change, "bool")
  | "StepSlotTransition" => (change, "SlotState")
  | "ViewValid" => (counts, "bool")
  | "RingOccupancy" => (counts, "u32")
  | "SlotIndex" => ([val "index" "u32"], "u32")
  | "LowByte" => ([val "v" "u32"], "u8")
  | "PayloadLimit" => ([op], "usize")
  | "UsizeToU32" => ([size "v"], "u32")
  | "SlotStateCode" => ([val "state" "SlotState"], "u8")
  | "DecodeSlotState" => ([byte "code"], "SlotState")
  | "InitGeneration" => ([ref "ring" "RingHeader"; gen], "bool")
  | "WriteSlotStateBytes" =>
      ([write "meta"; size "metaOff"; byte "stateCode"; byte "readers"], "Unit")
  | "ReadU32" => ([read "buf"; size "off"], "u32")
  | "WriteU32" => ([write "buf"; size "off"; val "v" "u32"], "Unit")
  | "HasLiveRequestId" => ([ring; read "meta"; id], "bool")
  | "CanTake" => ([ring; read "meta"; size "capacity"], "bool")
  | "CanSubmit" => ([ring; read "meta"; gen; id; op; size "extent"; size "length"], "bool")
  | "CopyStagedPrefix" =>
      ([write "dst"; read "staging"; size "stageOff"; size "count"], "Unit")
  | "Submit" => ([ref "ring" "RingHeader"; write "meta"; write "staging"; gen; id; op;
      read "src"; size "extent"; size "length"; ref "signal" "u32"], "bool")
  | "Take" => ([ref "ring" "RingHeader"; write "meta"; read "staging"; write "dst";
      size "capacity"; ref "outLength" "usize"; ref "outRequestId" "u32"], "bool")
  | _ => ([], "")
  end.

Definition signature fn := map passing (fst (contract fn)).

Fixpoint same_inputs expected actual :=
  match expected, actual with
  | [], [] => true
  | x :: xs, y :: ys =>
      String.eqb (identifier x) (identifier y) && String.eqb (passing x) (passing y) &&
      String.eqb (category x) (category y) && slot_kind_eqb (kind x) (kind y) &&
      same_inputs xs ys
  | _, _ => false
  end.

Fixpoint same_modes expected supplied :=
  match expected, supplied with
  | [], [] => true
  | x :: xs, y :: ys => String.eqb x y && same_modes xs ys
  | _, _ => false
  end.

Definition mode x := match x with Borrow m _ => m | _ => "byval" end.

Definition result_register fn :=
  if existsb (String.eqb fn) packet_names then 5 else
  if existsb (String.eqb fn) ("ViewValid" :: scalar_calls) then 6 else 22.

Definition tag x := option_map (fun i => EConst (N.of_nat i))
  (position x ["Free"; "Writing"; "Submitted"; "Accepted"; "Terminal"; "Reclaimed"]).

Definition register f x :=
  let names := map fst (layout f) in
  match names with
  | "ring" :: rest => position x (["ring.Generation"; "ring.Produced"; "ring.Consumed"] ++ rest)
  | _ => position x names
  end.

Definition labels p :=
  if String.eqb (category p) "RingHeader"
  then ["ring.Generation"; "ring.Produced"; "ring.Consumed"] else [identifier p].

Fixpoint numbered f i names :=
  match names with
  | [] => true
  | x :: rest =>
      match register f x with
      | Some r => Nat.eqb i r && numbered f (S i) rest
      | None => false
      end
  end.

Definition interface f :=
  let expected := contract (name f) in
  negb (String.eqb (snd expected) "") &&
  same_inputs (fst expected) (inputs f) &&
  String.eqb (snd expected) (output_type f) &&
  numbered f 0 (flat_map labels (inputs f)).

Definition field f base key :=
  if String.eqb base "ring" then option_map EVar (register f (String.append "ring." key)) else
  do i <- register f base;
  match key with
  | "Length" => Some (ECapLen i)
  | "CanRead" => Some (ECapReadPerm i)
  | "CanWrite" => Some (ECapWritePerm i)
  | _ => None
  end.

Definition binary (op : string) x y :=
  match op with
  | "==" => Some (EBin BEq x y)
  | "!=" => Some (EUn UNot (EBin BEq x y))
  | "<" => Some (EBin BLt x y)
  | ">" => Some (EBin BLt y x)
  | "<=" => Some (EBin BLe x y)
  | ">=" => Some (EBin BLe y x)
  | "+" => Some (EBin BAdd x y)
  | "*" => Some (EBin BMul x y)
  | "&" => Some (EBin BAnd x y)
  | "|" => Some (EBin BOr x y)
  | "^" => Some (EBin BXor x y)
  | "ShiftLeft" => Some (EBin BShiftLeft x y)
  | "ShiftRight" => Some (EBin BShiftRight x y)
  | "WrappingAdd" => Some (EBin BAnd (EBin BAdd x y) (EConst 4294967295))
  | "WrappingSub" =>
    Some (EBin BAnd (EBin BSub (EBin BAdd x (EConst 4294967296)) y) (EConst 4294967295))
  | _ => None
  end.

(* An offset is folded only for a nonescaping service slice. Each direct
   byte access through it must be within the declared constant width. *)
Definition views := list (string * (nat * IRExpr * term)).
Definition access (aliases : views) cap index :=
  do row <- find (fun p => String.eqb cap (fst p)) aliases;
  let '(base, off, width) := snd row in
  match index, width with
  | Literal i, Literal size =>
    if N.ltb i size then Some (base, EBin BAdd off (EConst i)) else None
  | _, _ => None
  end.

Definition expression := nat -> term -> option (nat * list IRStmt * IRExpr).

(* Nontrivial by-value arguments reserve their destination before their
   subexpressions. The ring occupies the first three argument registers. *)
Fixpoint arguments f (run : expression) fresh args : option (nat * list IRStmt * list nat) :=
  match args with
  | [] => Some (fresh, [], [])
  | arg :: rest =>
    do (n, setup, regs) <-
      (match arg with
       | Borrow _ (Var "ring") => Some (fresh, [], [0; 1; 2])
       | Var x | Borrow _ (Var x) =>
         do r <- register f x; Some (fresh, [], [r])
       | Field (Var "ring") key =>
         do r <- register f (String.append "ring." key); Some (fresh, [], [r])
       | _ =>
         do (n, code, v) <- run (S fresh) arg;
         Some (n, code ++ [IRValAssign fresh v], [fresh])
       end);
    do (m, suffix, tail) <- arguments f run n rest;
    Some (m, setup ++ suffix, regs ++ tail)
  end.

Definition invoke f run calls fresh fn args dst :=
  do id <- position fn calls;
  do (n, setup, regs) <- arguments f run fresh args;
  if same_modes (signature fn) (map mode args)
  then Some (n, setup ++ [IRCall id regs dst]) else None.

Fixpoint value fuel f aliases : expression :=
  match fuel with
  | O => fun _ _ => None
  | S k => fun fresh x =>
    let atom v := Some (fresh, @nil IRStmt, v) in
    let run := value k f aliases in
    match x with
    | Literal n => atom (EConst n)
    | Boolean b => atom (EConst (bool_to_N b))
    | UnitValue => atom (EConst 0)
    | Var key => do i <- register f key; atom (EVar i)
    | Field (Var base) key => do v <- field f base key; atom v
    | Tag key => do v <- tag key; atom v
    | Test arg key =>
      do a <- tag key;
      do (n, setup, v) <- run fresh arg;
      Some (n, setup, EBin BEq v a)
    | Unary "!" arg =>
      do (n, setup, v) <- run fresh arg;
      Some (n, setup, EUn UNot v)
    | Intrinsic "From" (Var _) [arg] => run fresh arg
    | Binary op a b | Intrinsic op a [b] =>
      do (n, before, u) <- run fresh a;
      do (m, after, v) <- run n b;
      do e <- binary op u v;
      Some (m, before ++ after, e)
    | Disjoint (Var a) [Var b] =>
      do i <- register f a;
      do j <- register f b;
      let ends p q := EBin BLe (EBin BAdd (ECapBase p) (ECapLen p)) (ECapBase q) in
      atom (EBin BOr (ends i j) (ends j i))
    | Call fn args =>
      do (n, setup) <- invoke f run service_names (S fresh) fn args fresh;
      Some (n, setup, EVar fresh)
    | ReadAt (Var cap) index =>
      do (r, i) <- access aliases cap index;
      Some (S fresh, [IRRead fresh r i], EVar fresh)
    | _ => None
    end
  end.

Definition pure f x :=
  do (n, setup, v) <- value 32 f [] 5 x;
  match setup with [] => Some v | _ => None end.

Definition sequence (xs : list IRStmt) tail := fold_right IRSeq tail xs.

Fixpoint condition f aliases fresh x yes no :=
  match x with
  | Short "||" a b =>
    do (n, tail) <- condition f aliases fresh b yes no;
    condition f aliases n a yes tail
  | _ =>
    do (n, setup, test) <- value 32 f aliases fresh x;
    Some (n, sequence setup (IRBranch test yes no))
  end.

Definition increment i := IRValAssign i (EBin BAdd (EVar i) (EConst 1)).

Definition widths i (piece : nat -> IRStmt) :=
  fold_right (fun n next =>
    IRBranch (EBin BEq (EVar i) (EConst (N.of_nat n))) (piece n) next)
    (IRFailExit 5) (seq 0 5).

Definition packet_store f x :=
  match x with
  | WriteAt (Var cap) idx arg =>
    do r <- register f cap;
    do i <- pure f idx;
    do v <- pure f arg;
    Some (IRWrite r i v)
  | _ => None
  end.

Definition packet_load f arg dst :=
  match arg with
  | ReadAt (Var cap) idx =>
    do r <- register f cap;
    do i <- pure f idx;
    Some (IRRead dst r i)
  | _ => None
  end.

Definition assignment f arg dst :=
  match arg with
  | ReadAt _ _ => packet_load f arg dst
  | Call fn args =>
    do (_, setup) <- invoke f (value 32 f []) packet_names 10 fn args dst;
    match setup with [call] => Some call | _ => None end
  | _ => do v <- pure f arg; Some (IRValAssign dst v)
  end.

Definition packet_step f capacity it stop stmt :=
  do i <- register f it;
  match stop, stmt with
  | Field (Var _) "Length", WriteAt _ _ _ =>
    do bound <- pure f stop;
    do write <- packet_store f stmt;
    Some (IRLoop capacity (EBin BLt (EVar i) bound) (IRSeq write (increment i)))
  | Literal count, Branch guard (Block [Update dst (Binary "^" lhs rhs)]) Skip =>
    do test <- pure f guard;
    do r <- register f dst;
    do arg <- pure f lhs;
    do read <- packet_load f rhs 5;
    let update := IRSeq read (IRValAssign r (EBin BXor arg (EVar 5))) in
    Some (IRLoop (N.to_nat count) (EConst 1) (IRSeq (IRBranch test update IRNop) (increment i)))
  | _, _ => None
  end.

Definition packet_copy f stmts :=
  match stmts with
  | [Move d dr (Narrow (Var d0) [Literal off; Var width]); Spill d' dr';
     Move s sr (Narrow (Var s0) [Literal start; Var size]); Spill s' sr';
     Evaluate (Copy (Var dst) [Var src; Var count])] =>
    do rd <- register f dst;
    do rs <- register f src;
    do a <- register f d0;
    do b <- register f s0;
    do i <- register f count;
    if String.eqb d d' && String.eqb s s' && Nat.eqb dr dr' && Nat.eqb sr sr' &&
       String.eqb d dst && String.eqb s src && Nat.eqb dr rd && Nat.eqb sr rs &&
       String.eqb width count && String.eqb size count then
      let step := IRSeq (IRRead 6 rs (EVar 5))
                    (IRSeq (IRWrite rd (EVar 5) (EVar 6)) (increment 5)) in
      Some (widths i (fun n =>
        sequence [IRCap rd a (CapNarrow (N.to_nat off) n); IRSpillCap rd rd;
                  IRCap rs b (CapNarrow (N.to_nat start) n); IRSpillCap rs rs;
                  IRValAssign 5 (EConst 0)] (IRLoop n (EConst 1) step)))
    else None
  | _ => None
  end.

Definition packet_statement f capacity stmt :=
  match stmt with
  | WriteAt _ _ _ => do w <- packet_store f stmt; Some [w]
  | Assign x dst arg =>
    do i <- register f x;
    do s <- assignment f arg dst;
    if Nat.eqb i dst then Some [s] else None
  | Loop it initial stop (Block [step]) =>
    do i <- register f it;
    do v <- pure f initial;
    do loop <- packet_step f capacity it stop step;
    Some [IRValAssign i v; loop]
  | Move x dst (Attenuate (Narrow (Var cap) [Literal off; Literal width]) rd wr) =>
    do i <- register f x;
    do j <- register f cap;
    if Nat.eqb i dst then
      Some [IRCap dst j (CapNarrow (N.to_nat off) (N.to_nat width)); IRCap dst dst (CapAttenuate rd wr)]
    else None
  | Spill x slot =>
    do i <- register f x;
    if Nat.eqb i slot then Some [IRSpillCap slot i] else None
  | Evaluate (Clear (Var cap) [Literal off; Literal count; arg]) =>
    do r <- register f cap;
    do v <- pure f arg;
    let write i := IRWrite r (EConst (N.add off (N.of_nat i))) v in
    match rev (map write (seq 0 (N.to_nat count))) with
    | last :: rest => Some [sequence (rev rest) last]
    | [] => None
    end
  | Branch guard (Block [Fail (Construct "Err" [Tag error])]) Skip =>
    do i <- position error ["FramingShort"; "BadMagicOrFlags"; "LengthOutOfBounds"; "ChecksumRejected"];
    do (_, branch) <- condition f [] 10 guard (IRFailExit (N.of_nat (S i))) IRNop;
    Some [branch]
  | Evaluate (Call fn args) => do s <- assignment f (Call fn args) 8; Some [s]
  | Return (Construct "Ok" [Construct "ValidatedPacket"
      [amount; Borrow "in" (Attenuate (Narrow (Var cap) [Literal off; Var width]) rd wr)]]) =>
    do v <- pure f amount;
    do i <- register f width;
    do r <- register f cap;
    Some [IRValAssign 8 v; widths i (fun n => IRCap 9 r (CapNarrow (N.to_nat off) n));
          IRCap 9 9 (CapAttenuate rd wr)]
  | Return (Var x) =>
    do i <- register f x;
    if String.eqb (name f) "PrepareSliceHeader" then
      if Nat.eqb i 2 then Some [] else None
    else Some [IRValAssign 5 (EVar i)]
  | _ => None
  end.

Fixpoint packet_code f capacity stmts :=
  match stmts with
  | [] => Some []
  | x :: xs =>
    do first <- packet_statement f capacity x;
    do rest <- packet_code f capacity xs;
    Some (first ++ rest)
  end.

Definition packet f capacity stmts :=
  if String.eqb (name f) "CopyPacketToDst" then packet_copy f stmts else
  do code <- packet_code f capacity stmts;
  match rev code with
  | last :: rest => Some (sequence (rev rest) last)
  | [] => None
  end.

(* Constructor matches retain source order. A conversion binds the value
   only on its successful arm. The local scalar convention uses scratch
   register five for either a call or a conversion, and six for the result. *)
Fixpoint choices f selector arms :=
  match arms with
  | [] => Some (IRFailExit 1)
  | Arm state [] (Block [Return x]) :: rest =>
    do code <- tag state;
    do action <-
      (match x with
       | Short "&&" a b =>
         do guard <- pure f a;
         do v <- pure f b;
         Some (IRBranch guard (IRValAssign 6 v) (IRValAssign 6 (EConst 0)))
       | _ => do v <- pure f x; Some (IRValAssign 6 v)
       end);
    do suffix <- choices f selector rest;
    Some (IRBranch (EBin BEq selector code) action suffix)
  | _ => None
  end.

Fixpoint scalar f stmts :=
  match stmts with
  | [Cases (Intrinsic "TryFrom" (Var kind) [arg])
      [Arm "Ok" [Some x] (Block [Return yes]); Arm "Err" [None] (Block [Return no])]] =>
    do limit <- (match kind with "u8" => Some 256%N | "u32" => Some 4294967296%N | _ => None end);
    do dst <- register f x;
    do v <- pure f arg;
    do a <- pure f yes;
    do b <- pure f no;
    Some (IRSeq (IRValAssign 5 v) (IRBranch (EBin BLt (EVar 5) (EConst limit))
      (IRSeq (IRValAssign dst (EVar 5)) (IRValAssign 6 a)) (IRValAssign 6 b)))
  | [Cases arg arms] => do v <- pure f arg; choices f v arms
  | [Return x] =>
    do (_, code, result) <- value 32 f [] 5 x;
    Some (sequence code (IRValAssign 6 result))
  | Branch test (Block [Return x]) Skip :: rest =>
    do v <- pure f x;
    do tail <- scalar f rest;
    do (_, branch) <- condition f [] 5 test (IRValAssign 6 v) tail;
    Some branch
  | Assign x slot arg :: rest =>
    do r <- register f x;
    do v <- pure f arg;
    do tail <- scalar f rest;
    if Nat.eqb r slot then Some (IRSeq (IRValAssign r v) tail) else None
  | _ => None
  end.

Definition prefix f (aliases : views) dst src count :=
  do target <- find (fun p => String.eqb dst (fst p)) aliases;
  do origin <- find (fun p => String.eqb src (fst p)) aliases;
  let '(d, off, width) := snd target in
  let '(s, start, size) := snd origin in
  match width, size with
  | Var w, Var l =>
    do i <- register f count;
    if String.eqb w count && String.eqb l count then
      Some (IRSeq (IRValAssign 80 (EConst 0))
        (IRLoop 4096 (EBin BLt (EVar 80) (EVar i))
          (IRSeq (IRRead 81 s (EBin BAdd start (EVar 80)))
            (IRSeq (IRWrite d (EBin BAdd off (EVar 80)) (EVar 81)) (increment 80)))))
    else None
  | _, _ => None
  end.

Definition service_statement f aliases fresh stmt :=
  let run := value 32 f aliases in
  let assign dst arg :=
    do (n, setup, v) <- run fresh arg;
    Some (n, setup ++ [IRValAssign dst v]) in
  match stmt with
  | Assign x slot arg =>
    do i <- position x (map fst (layout f));
    do dst <- register f x;
    if Nat.eqb i slot then
      match arg with
      | Call fn args => invoke f run service_names fresh fn args dst
      | _ => assign dst arg
      end
    else None
  | Update place arg => do dst <- register f place; assign dst arg
  | WriteAt (Var base) idx arg =>
    do (r, off) <- access aliases base idx;
    do (n, setup, v) <- run fresh arg;
    Some (n, setup ++ [IRWrite r off v])
  | Evaluate (Call fn args) => invoke f run service_names fresh fn args 23
  | Evaluate (Copy (Var dst) [Var src; Var count]) =>
    do code <- prefix f aliases dst src count;
    Some (fresh, [code])
  | _ => None
  end.

Definition valid_extent f width :=
  match width with
  | Literal n =>
    let word := String.eqb (name f) "WriteU32" || String.eqb (name f) "ReadU32" in
    N.eqb n (if word then 4 else 16)
  | Var x => String.eqb x "length" || String.eqb x "count"
  | _ => false
  end.

(* A return ends the current path. Compile the fallthrough continuation
   before its guard to reproduce the service's scratch-register convention.
   Slice declarations are scoped to the remainder of their own block. *)
Fixpoint service fuel f aliases fresh stmts tail : option (nat * IRStmt) :=
  match fuel with
  | O => None
  | S k =>
    match stmts with
    | [] => Some (fresh, tail)
    | [Return arg] =>
      do (n, setup, v) <- value 32 f aliases fresh arg;
      Some (n, sequence setup (IRValAssign 22 v))
    | Move x slot (Narrow (Var owner) [start; width]) :: Spill y slot' :: rest =>
      do i <- position x (map fst (layout f));
      do parent <- register f owner;
      do off <- pure f start;
      if String.eqb x y && Nat.eqb i slot && Nat.eqb i slot' && valid_extent f width
      then service k f ((x, (parent, off, width)) :: aliases) fresh rest tail
      else None
    | Branch guard (Block yes) Skip :: rest =>
      do (n, on_true) <- service k f aliases fresh yes IRNop;
      match yes with
      | [Return _] =>
        do (m, on_false) <- service k f aliases n rest tail;
        condition f aliases m guard on_true on_false
      | _ =>
        do (m, branch) <- condition f aliases n guard on_true IRNop;
        do (p, next) <- service k f aliases m rest tail;
        Some (p, IRSeq branch next)
      end
    | Loop it first last (Block steps) :: rest =>
      do i <- register f it;
      do a <- pure f first;
      do b <- pure f last;
      do (n, step) <- service k f aliases fresh steps (increment i);
      do (m, next) <- service k f aliases n rest tail;
      Some (m, IRSeq (IRValAssign i a) (IRSeq (IRLoop 64 (EBin BLt (EVar i) b) step) next))
    | x :: rest =>
      do (n, setup) <- service_statement f aliases fresh x;
      do (m, next) <- service k f aliases n rest tail;
      Some (m, sequence setup next)
    end
  end.

Definition read_body f capacity stmts :=
  if existsb (String.eqb (name f)) ("ViewValid" :: service_names) then
    if Nat.eqb (result_register (name f)) 6 then scalar f stmts else
    do (next, code) <- service 64 f [] 24 stmts IRNop;
    if next <=? 80 then Some code else None
  else packet f capacity stmts.

Definition interpret f capacity :=
  match body f with
  | Block stmts =>
    if interface f
    then option_map (IRFrame (map snd (layout f))) (read_body f capacity stmts) else None
  | _ => None
  end.

Definition run f capacity env depth st :=
  do code <- interpret f capacity;
  StageTrace.traced depth env code st [].

(* Apply the common evaluator and frame laws to the same code. Budget
   coverage holds even for prefixes that run out of evaluation depth. *)
Theorem observations f capacity code env charge budget :
  interpret f capacity = Some code ->
  StageFrames.peak env charge 256 code = Some budget ->
  forall depth st,
    StageFrames.fits env charge depth budget code st = true /\
    option_map fst (run f capacity env depth st) = eval_stage0 depth env code st /\
    forall result seen, run f capacity env depth st = Some (result, seen) ->
      StageTrace.replay (st_mem st) seen = Some (st_mem (res_state result)).
Proof.
  intros code_ok peak depth st. unfold run. rewrite code_ok. split.
  - eapply StageFrames.sufficient; [exact peak|apply Nat.le_refl].
  - split; [apply StageTrace.forget_events|].
    intros result seen E. eapply StageTrace.trace_memory; [|exact E]. reflexivity.
Qed.

End StageProjection.
