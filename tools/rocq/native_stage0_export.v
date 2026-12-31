(* SPDX-License-Identifier: Apache-2.0 *)
(* Read the exact [erased export](../toolchain/native_stage0_ir.py)
   before [projection](native_stage0_projection.v#interpret). *)
From Stdlib Require Import Strings.Ascii Strings.String Lists.List NArith.NArith.
Require Import native_stage0_ir native_stage0_trace native_stage0_frames native_stage0_projection.
Import NativeStage0IR StageProjection ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope N_scope.

Local Notation "'do' x <- a ; b" :=
  (match a with Some x => b | _ => None end)
  (at level 10, x pattern, a at level 100, b at level 200).

Module StageJSON.

(* The clients use sorted compact JSON with unsigned numbers, unescaped
   printable ASCII strings and bounded container depth and width. *)
Inductive json :=
| Null | Bit (b : bool) | Number (n : N) | Text (s : string)
| Array (xs : list json) | Object (fields : list (string * json)).

Definition parser A := string -> option (A * string).

Definition decimal (c : ascii) :=
  match c with
  | "0"%char => Some 0 | "1"%char => Some 1 | "2"%char => Some 2
  | "3"%char => Some 3 | "4"%char => Some 4 | "5"%char => Some 5
  | "6"%char => Some 6 | "7"%char => Some 7 | "8"%char => Some 8
  | "9"%char => Some 9 | _ => None
  end.

Fixpoint digits n s : N * string :=
  match s with
  | EmptyString => (n, s)
  | String c rest =>
    match decimal c with
    | Some d => digits (10 * n + d) rest
    | None => (n, s)
    end
  end.

Fixpoint quoted (s : string) : option (string * string) :=
  match s with
  | String """" rest => Some ("", rest)
  | String "\" _ => None
  | String (Ascii true true true true true true true false) _ => None
  | String (Ascii _ _ _ _ _ false false _) _ => None
  | String (Ascii _ _ _ _ _ _ _ true) _ => None
  | String c rest =>
    do (word, tail) <- quoted rest;
    Some (String c word, tail)
  | _ => None
  end.

Fixpoint members {A} (item : parser A) close fuel s : option (list A * string) :=
  match fuel with
  | O => None
  | S k =>
    do (x, suffix) <- item s;
    match suffix with
    | String "," rest =>
      do (xs, tail) <- members item close k rest;
      Some (x :: xs, tail)
    | String c rest => if Ascii.eqb c close then Some ([x], rest) else None
    | _ => None
    end
  end.

Definition entry (read : parser json) (s : string) :=
  match s with
  | String """" rest =>
    do (key, tail) <- quoted rest;
    match tail with
    | String ":" after =>
      do (x, suffix) <- read after;
      Some ((key, x), suffix)
    | _ => None
    end
  | _ => None
  end.

Fixpoint ordered (rows : list (string * json)) :=
  match rows with
  | (x, _) :: (((y, _) :: _) as tail) =>
    match String.compare x y with Lt => ordered tail | _ => false end
  | _ => true
  end.

Fixpoint parse (depth : nat) : parser json :=
  match depth with
  | O => fun _ => None
  | S k => fun s =>
    match s with
    | String "{" (String "}" tail) => Some (Object [], tail)
    | String "{" rest =>
      do (rows, tail) <- members (entry (parse k)) "}"%char 64%nat rest;
      if ordered rows then Some (Object rows, tail) else None
    | String "[" (String "]" tail) => Some (Array [], tail)
    | String "[" rest =>
      do (xs, tail) <- members (parse k) "]"%char 64%nat rest;
      Some (Array xs, tail)
    | String """" rest =>
      do (x, tail) <- quoted rest;
      Some (Text x, tail)
    | String "n" (String "u" (String "l" (String "l" tail))) => Some (Null, tail)
    | String "t" (String "r" (String "u" (String "e" tail))) => Some (Bit true, tail)
    | String "f" (String "a" (String "l" (String "s" (String "e" tail)))) => Some (Bit false, tail)
    | String "0" tail => Some (Number 0, tail)
    | String c rest =>
      do d <- decimal c;
      let '(n, tail) := digits d rest in Some (Number n, tail)
    | _ => None
    end
  end.

Definition document bytes :=
  match parse 64 bytes with
  | Some (x, EmptyString) => Some x
  | _ => None
  end.

Example malformed :
  document "{""x"":0,""x"":1}" = None /\ document "{""x"":0,}" = None /\
  document "[01]" = None /\ document "[1,2]" = Some (Array [Number 1; Number 2]) /\
  document "null[]" = None /\ document "[] " = None /\ document "{""x"":[" = None.
Proof. vm_compute. repeat split. Qed.

End StageJSON.

Module StageExport.
Import StageJSON.

Definition fields := list (string * json).

Fixpoint collect {A B} (read : A -> option B) xs :=
  match xs with
  | [] => Some []
  | x :: rest =>
    do v <- read x;
    do tail <- collect read rest;
    Some (v :: tail)
  end.

(* Exact sorted key lists make unexpected fields and wrong arities fail. *)
Fixpoint values (rows : fields) keys : option (list json) :=
  match rows, keys with
  | [], [] => Some []
  | (x, v) :: rest, y :: suffix =>
    if String.eqb x y then option_map (cons v) (values rest suffix) else None
  | _, _ => None
  end.

Definition valid_span node :=
  match node with
  | Array [Number a; Number b] => a <=? b
  | _ => false
  end.

Definition hex c :=
  match c with
  | "a"%char | "A"%char => Some 10 | "b"%char | "B"%char => Some 11
  | "c"%char | "C"%char => Some 12 | "d"%char | "D"%char => Some 13
  | "e"%char | "E"%char => Some 14 | "f"%char | "F"%char => Some 15
  | _ => decimal c
  end.

Fixpoint numeral (digit : ascii -> option N) base n s :=
  match s with
  | EmptyString => Some n
  | String c rest =>
    do d <- digit c;
    numeral digit base (base * n + d) rest
  end.

Definition literal s :=
  match s with
  | "" | "0x" => None
  | String "0" (String "x" rest) => numeral hex 16 0 rest
  | _ => numeral decimal 10 0 s
  end.

Definition constant (row : string * json) :=
  let '(key, entry) := row in
  match entry with
  | Object xs =>
    do [Text s; span; Text kind] <- values xs ["literal"; "span"; "type"];
    do n <- literal s;
    do top <- (match kind with
               | "u8" => Some 256 | "u32" => Some 4294967296
               | "usize" => Some 18446744073709551616 | _ => None
               end);
    if (valid_span span && (n <? top))%bool then Some (key, (s, kind)) else None
  | _ => None
  end.

Record slot := Slot {
  local : string;
  storage : SlotKind;
  annotation : string
}.

Definition read_slot expected node :=
  match node with
  | Object xs =>
    do [Text key; Number index; Text kind; Text ty] <- values xs ["name"; "slot"; "slot_kind"; "type"];
    do k <- (match kind with "int" => Some SlotInt | "cap" => Some SlotCap | _ => None end);
    if N.eqb expected index then Some (Slot key k ty) else None
  | _ => None
  end.

Fixpoint read_slots i xs :=
  match xs with
  | [] => Some []
  | x :: rest =>
    do row <- read_slot i x;
    do tail <- read_slots (N.succ i) rest;
    if existsb (fun other => String.eqb (local row) (local other)) tail
    then None else Some (row :: tail)
  end.

Definition conforms (expected : slot) i node :=
  match read_slot i node with
  | Some actual =>
    (String.eqb (local expected) (local actual) &&
     String.eqb (annotation expected) (annotation actual) &&
     match storage expected, storage actual with
     | SlotInt, SlotInt | SlotCap, SlotCap => true | _, _ => false
     end)%bool
  | _ => false
  end.

Fixpoint parameters slots i xs :=
  match xs, slots with
  | [], _ => Some []
  | Object (("mode", Text m) :: fields) :: rest, row :: tail =>
    if conforms row i (Object fields) then
      option_map (cons (Param (local row) m (annotation row) (storage row)))
        (parameters tail (N.succ i) rest)
    else None
  | _, _ => None
  end.

Definition slot_at (slots : list slot) i :=
  if i <? N.of_nat (List.length slots) then nth_error slots (N.to_nat i) else None.

Definition binding slots node :=
  match node with
  | Null => Some None
  | Object fields =>
    do [_; Number i; Text "int"; _] <- values fields ["name"; "slot"; "slot_kind"; "type"];
    do row <- slot_at slots i;
    if conforms row i node then Some (Some (local row)) else None
  | _ => None
  end.

Definition metadata (row : string * json) :=
  match fst row with
  | "op" | "rule_family" | "site_id" | "span" => true
  | _ => false
  end.

Definition instruction node :=
  match node with
  | Object fields =>
    let '(info, args) := partition metadata fields in
    do [Text op; Text family; Text site; span] <- values info ["op"; "rule_family"; "site_id"; "span"];
    if (valid_span span && negb (String.eqb site ""))%bool
    then Some (op, family, span, args) else None
  | _ => None
  end.

Fixpoint tree fuel constants slots (node : json) : option term :=
  match fuel with
  | O => None
  | S k =>
    do (op, family, _, attrs) <- instruction node;
    let expect rf keys := if String.eqb family rf then values attrs keys else None in
    let child := tree k constants slots in
    let children := collect child in
    let store key i kind rhs :=
      do dst <- slot_at slots i;
      if String.eqb key (local dst) then
        match kind, storage dst with
        | SlotInt, SlotInt => option_map (Assign key (N.to_nat i)) (child rhs)
        | SlotCap, SlotCap => option_map (Move key (N.to_nat i)) (child rhs)
        | _, _ => None
        end
      else None in
    match op with
    | "var" =>
      do [Text x] <- expect "value" ["name"]; Some (Var x)
    | "const_nat" =>
      match expect "value" ["literal"] with
      | Some [Text s] => option_map Literal (literal s)
      | _ =>
        do [Text key; Text s; Text ty] <- expect "value" ["constant"; "literal"; "type"];
        do (_, (value, kind)) <- find (fun p => String.eqb key (fst p)) constants;
        if (String.eqb value s && String.eqb ty kind)%bool then option_map Literal (literal s)
        else None
      end
    | "const_bool" =>
      do [Bit b] <- expect "value" ["literal"]; Some (Boolean b)
    | "const_unit" =>
      do [Null] <- expect "value" ["literal"]; Some UnitValue
    | "read_field" =>
      do [Text key; target] <- expect "read" ["field"; "target"];
      do x <- child target; Some (Field x key)
    | "scalar_unary" =>
      do [expr; Text symbol] <- expect "value" ["expr"; "operator"];
      option_map (Unary symbol) (child expr)
    | "scalar_binary" =>
      do [a; Text symbol; b] <- expect "value" ["left"; "operator"; "right"];
      do x <- child a; do y <- child b; Some (Binary symbol x y)
    | "short_circuit_branch" =>
      do [Bit true; a; Bit true; Text symbol; b] <- expect "branch"
        ["all_exits_restore_loans"; "left"; "loans_balanced"; "operator"; "right"];
      do x <- child a; do y <- child b; Some (Short symbol x y)
    | "scalar_intrinsic" =>
      do [Array args; Text fn; target] <- expect "value" ["args"; "intrinsic"; "target"];
      do x <- child target; option_map (Intrinsic fn x) (children args)
    | "construct_value" =>
      do [Array args; Text ctor] <- expect "value" ["args"; "ctor"];
      option_map (Construct ctor) (children args)
    | "construct_union" =>
      do [Text ctor] <- expect "value" ["ctor"]; Some (Tag ctor)
    | "pattern_test" =>
      do [Bit true; Array []; Text ctor; Bit true; Text "constructor_pattern"; x] <- expect "branch"
        ["all_exits_restore_loans"; "bindings"; "ctor"; "loans_balanced"; "pattern_kind"; "value"];
      do v <- child x; Some (Test v ctor)
    | "cap_borrow" =>
      do [expr; Text m] <- expect "capability" ["expr"; "mode"];
      option_map (Borrow m) (child expr)
    | "call_static" =>
      do [Array args; Text fn; Bit true] <- expect "call" ["args"; "callee"; "preserves_caller_frame"];
      option_map (Call fn) (children args)
    | "cap_disjoint" =>
      do [Array args; cap] <- expect "read" ["args"; "cap"];
      do x <- child cap; option_map (Disjoint x) (children args)
    | "cap_narrow" =>
      do [Array args; Bit true; cap; Bit false] <- expect "capability"
        ["args"; "bounds_checked"; "cap"; "widens_bounds"];
      do x <- child cap; option_map (Narrow x) (children args)
    | "cap_attenuate" =>
      do [cap; Bit rd; Bit wr; Bit false] <- expect "capability"
        ["cap"; "keep_read"; "keep_write"; "raises_perms"];
      do x <- child cap; Some (Attenuate x rd wr)
    | "mem_read" =>
      do [cap; index] <- expect "read" ["cap"; "index"];
      do x <- child cap; option_map (ReadAt x) (child index)
    | "mem_write" =>
      do [cap; index; value] <- expect "write" ["cap"; "index"; "value"];
      do x <- child cap; do i <- child index; option_map (WriteAt x i) (child value)
    | "mem_fill" =>
      do [Array args; cap] <- expect "write" ["args"; "cap"];
      do x <- child cap; option_map (Clear x) (children args)
    | "mem_copyprefix" =>
      do [Array args; cap] <- expect "write" ["args"; "cap"];
      do x <- child cap; option_map (Copy x) (children args)
    | "val_assign" =>
      do [Text x; expr; Number i; Text "int"] <- expect "value" ["dst"; "expr"; "slot"; "slot_kind"];
      store x i SlotInt expr
    | "cap_move" =>
      do [Text x; expr; Number i; Text "cap"] <- expect "capability" ["dst"; "expr"; "slot"; "slot_kind"];
      store x i SlotCap expr
    | "cap_spill" =>
      do [Number i; Text "cap"; Text x] <- expect "capability" ["slot"; "slot_kind"; "src"];
      do (Slot key SlotCap _) <- slot_at slots i;
      if String.eqb key x then Some (Spill x (N.to_nat i)) else None
    | "place_write" =>
      do [Text "="; Text place; value] <- expect "write" ["operator"; "place"; "value"];
      option_map (Update place) (child value)
    | "eval_stmt" =>
      do [expr] <- expect "sequence" ["expr"]; option_map Evaluate (child expr)
    | "seq" =>
      do [Array xs] <- expect "sequence" ["stmts"]; option_map Block (children xs)
    | "nop" =>
      do [] <- expect "sequence" []; Some Skip
    | "branch" =>
      do [Bit true; cond; no; Bit true; yes] <- expect "branch"
        ["all_exits_restore_loans"; "cond"; "else"; "loans_balanced"; "then"];
      do x <- child cond; do y <- child yes; option_map (Branch x y) (child no)
    | "loop_bounded" =>
      do [stmts; Text "finite_range"; Bit true; stop; Text iter; Bit true; start] <- expect "loop"
        ["body"; "bound_kind"; "bounded"; "end"; "iter"; "loans_restored_per_iter"; "start"];
      do a <- child start; do b <- child stop; option_map (Loop iter a b) (child stmts)
    | "ret" =>
      do [Bit true; value] <- expect "value" ["loans_restored"; "value"];
      option_map Return (child value)
    | "fail_exit" =>
      do [Bit true; Array []; value] <- expect "branch" ["loans_restored"; "pending_loans"; "value"];
      option_map Fail (child value)
    | "branch_match" =>
      do [Bit true; Array arms; Bit true; scrutinee] <- expect "branch"
        ["all_exits_restore_loans"; "arms"; "loans_balanced"; "scrutinee"];
      do x <- child scrutinee; option_map (Cases x) (children arms)
    | "branch_arm" =>
      do [Array bindings; stmts; Text ctor; Bit true; Text "constructor_pattern"] <- expect "branch"
        ["bindings"; "body"; "ctor"; "loans_restored"; "pattern_kind"];
      do names <- collect (binding slots) bindings;
      option_map (Arm ctor names) (child stmts)
    | _ => None
    end
  end.

Definition function constants node :=
  match node with
  | Object fields =>
    do [frame; Text key; Array params; Text result; Array [Number a; Number b]] <-
      values fields ["frame"; "name"; "parameters"; "result_type"; "span"];
    do ("frame", "frame", Array [Number x; Number y], args) <- instruction frame;
    do [stmt; Bit false; Text fn; Number 0; Bit true; Array rows] <- values args
      ["body"; "dynamic_allocation"; "function"; "integer_capability_spills";
       "loan_disciplined"; "spill_slots"];
    do slots <- read_slots 0 rows;
    do formals <- parameters slots 0 params;
    do code <- tree 64 constants slots stmt;
    if (String.eqb key fn && N.eqb a x && N.eqb b y)%bool then
      Some (Frame key formals result (map (fun r => (local r, storage r)) slots) code)
    else None
  | _ => None
  end.

Fixpoint unique fs :=
  match fs with
  | [] => true
  | f :: rest => if existsb (fun g => String.eqb (name f) (name g)) rest then false else unique rest
  end.

Definition decode_document input client path digest :=
  do (Object fields) <- input;
  do [Object data; Array entries; Text m; Number 2; Text "holdfast-native-stage0-ir-v2"; Text p; Text d]
    <- values fields ["constants"; "functions"; "module"; "schema"; "scope"; "source_path"; "source_sha256"];
  do constants <- collect constant data;
  do functions <- collect (function constants) entries;
  if (String.eqb m client && String.eqb p path && String.eqb d digest && unique functions)%bool
  then Some functions else None.

Definition decode bytes := decode_document (document bytes).

Definition limit capacity f :=
  if String.eqb (name f) "PrepareSliceHeader" then capacity else O.

Definition project capacity f :=
  option_map (pair (name f)) (interpret f (limit capacity f)).

Definition load bytes client path digest capacity :=
  do functions <- decode bytes client path digest;
  collect (project capacity) functions.

Lemma collected {A B} (read : A -> option B) xs ys y :
  collect read xs = Some ys -> In y ys -> exists x, In x xs /\ read x = Some y.
Proof.
  revert ys. induction xs as [|x xs IH]; intros ys E; simpl in E.
  - inversion E; subst. contradiction.
  - destruct (read x) as [v|] eqn:V; [|discriminate].
    destruct (collect read xs) as [tail|] eqn:T; [|discriminate].
    inversion E; subst. intros [<-|H].
    + exists x. split; [left; reflexivity|exact V].
    + destruct (IH tail eq_refl H) as [z [I R]].
      exists z. split; [right; exact I|exact R].
Qed.

(* A lookup in a successful module projection has a complete decoded
   function whose execution pays the projected frame charge and reproduces
   each observed byte write, also on an error or trap. *)
Theorem observations bytes client path digest capacity entries fn code env charge budget :
  load bytes client path digest capacity = Some entries ->
  In (fn, code) entries ->
  StageFrames.peak env charge 256 code = Some budget ->
  exists fs f, decode bytes client path digest = Some fs /\ In f fs /\ name f = fn /\
    interpret f (limit capacity f) = Some code /\
    forall depth st,
      StageFrames.fits env charge depth budget code st = true /\
      option_map fst (run f (limit capacity f) env depth st) = eval_stage0 depth env code st /\
      forall result seen, run f (limit capacity f) env depth st = Some (result, seen) ->
        StageTrace.replay (st_mem st) seen = Some (st_mem (res_state result)).
Proof.
  unfold load. destruct (decode bytes client path digest) as [fs|]; [|discriminate].
  intros E I P. destruct (collected _ _ _ _ E I) as [f [H F]].
  unfold project in F. destruct (interpret f (limit capacity f)) as [c|] eqn:C; [|discriminate].
  inversion F; subst. exists fs, f. repeat (split; [assumption || reflexivity|]).
  apply StageProjection.observations; assumption.
Qed.

End StageExport.
