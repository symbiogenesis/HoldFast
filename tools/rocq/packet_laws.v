(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Strings.Ascii Strings.String Lists.List Bool.Bool NArith.NArith Numbers.DecimalString.
Require Import FirstSlice packet_authored_core packet_package_syntax packet_source_correspondence packet_auxiliary.
Import ListNotations HoldFast_HoldFast_FirstSlice PacketAuthoredCore.GuardSyntax.

(* Reconstruct the exported obligations of the [packet theorems](../../examples/first_slice.hf).
   Pair a bounded grammar with its interpretation. Generate both the tokens to
   match and the proposition to check from the same typed expressions. The
   kernel must accept each elaborated witness at the reconstructed type.
   Check the named existential witness and both capacity assertions as well.
   Compare each scenario's normalized post-state and view assertions to the
   validator's actual destination and returned value. *)
Module PacketLaws.

Local Open Scope string_scope.
Module P := PacketPackageSyntax.
Module A := PacketAuxiliary.
Local Abbreviation B := (holdfast_int 0).
Local Abbreviation U := (holdfast_int 4).
Local Abbreviation Span := (holdfast_Span B).
Local Abbreviation size := holdfast_nat_to_usize.

Record environment := bindings {
  spans : string -> Span;
  words : string -> U;
  bytes : string -> B
}.

Record term (A : Type) := expr { text : string; run : environment -> A }.
Arguments expr {A} _ _.
Arguments text {A} _.
Arguments run {A} _ _.

Definition literal {A} token (x : A) := expr token (fun _ => x).
Definition name_span x := expr x (fun e => spans e x).
Definition word x := expr x (fun e => words e x).
Definition byte x := expr x (fun e => bytes e x).
Definition old {A} (x : term A) := expr ("old(" ++ text x ++ ")") (run x).
Definition renamed {A} (x : term A) name := expr name (run x).
Definition binary {A C D} op (f : A -> C -> D) (x : term A) (y : term C) :=
  expr (text x ++ op ++ text y) (fun e => f (run x e) (run y e)).
Definition both := binary " && " holdfast_and.
Definition eqb := binary " == " (holdfast_int_eq 0).
Definition equ := binary " == " (holdfast_int_eq 4).
Definition lt := binary " < " (holdfast_int_lt 4).
Definition le := binary " <= " (holdfast_int_le 4).
Definition ge := binary " >= " (holdfast_int_ge 4).
Definition add := binary " + " (holdfast_int_add 4).
Definition xor := binary " ^ " (holdfast_int_xor 0).
Definition group {A} (x : term A) := renamed x ("(" ++ text x ++ ")").
Definition holds (x : term bool) := expr (text x) (fun e => run x e = true).
Definition equal (x y : term B) := binary " == " (@eq B) x y.
Definition neg (x : term bool) := expr ("!" ++ text x) (fun e => holdfast_not (run x e)).
Definition attribute {A} field (f : Span -> A) (x : term Span) :=
  expr (text x ++ "." ++ field) (fun e => f (run x e)).
Definition base := attribute "Base" (holdfast_Span_Base B).
Definition len := attribute "Length" (holdfast_Span_Length B).
Definition rd := attribute "CanRead" (holdfast_Span_CanRead B).
Definition wr := attribute "CanWrite" (holdfast_Span_CanWrite B).
Definition rw s := both (rd s) (wr s).
Definition read (s : term Span) (i : term U) :=
  expr (text s ++ "[" ++ text i ++ "]") (fun e => holdfast_Span_Read B (run s e) (run i e)).
Definition disjoint (s t : term Span) :=
  expr (text s ++ ".Disjoint(" ++ text t ++ ")")
    (fun e => holdfast_Span_Disjoint B (run s e) (run t e)).
Definition between lo i hi :=
  renamed (both (le lo i) (lt i hi)) (text lo ++ " <= " ++ text i ++ " < " ++ text hi).

(* Small literals and the three large bounds in the source. Use binary
   expansion for the latter to keep the replay independent of unary size. *)
Definition num n := literal (NilZero.string_of_uint (Nat.to_uint n)) (size n).
Definition byte_value n := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Definition octet token n (_ : PacketTyping.octet token = Some n) := literal token (byte_value n).
Fixpoint bits (width : nat) (n : N) : holdfast_bits :=
  match width with
  | 0 => holdfast_bnil
  | S k => holdfast_bcons (N.testbit n (N.of_nat k)) (bits k n)
  end.
Definition large token n := literal token (holdfast_mk_int 4 (bits 64 n)).
Definition billion := large "1_000_000_000" 1000000000%N.
Definition upper := large "1_000_000_004" 1000000004%N.
Definition base_limit := large "0xFFFF_0000" 0xFFFF0000%N.

Inductive parameter :=
| Ref (name : string) | Shared (name : string) | Size (name : string) | Byte (name : string).

Definition parameter_text p :=
  match p with
  | Ref x => "ref Span<byte> " ++ x
  | Shared x => "in Span<byte> " ++ x
  | Size x => "usize " ++ x
  | Byte x => "byte " ++ x
  end.

Definition set {A} (prev : string -> A) x v y := if String.eqb x y then v else prev y.

Fixpoint quantify ps e (body : environment -> Prop) : Prop :=
  match ps with
  | [] => body e
  | p :: rest =>
    match p with
    | Ref x | Shared x => forall s, quantify rest (bindings (set (spans e) x s) (words e) (bytes e)) body
    | Size x => forall i, quantify rest (bindings (spans e) (set (words e) x i) (bytes e)) body
    | Byte x => forall b, quantify rest (bindings (spans e) (words e) (set (bytes e) x b)) body
    end
  end.

Definition declaration name params (pre : list (term Prop)) (post : term Prop) steps assertion :=
  let signature := name ++ "(" ++ String.concat ", " (map parameter_text params) ++ ")" ++
    fold_right (fun x tail => " requires " ++ text x ++ tail) "" pre in
  (P.law signature (text post) steps assertion,
   forall e, quantify params e (fun env =>
     fold_right (fun x rest => run x env -> rest) (run post env) pre)).

Definition direct name params pre post steps :=
  declaration name params pre post steps (text post).

Definition s := name_span "s".
Definition idx := word "idx".
Definition frame := word "frameIdx".
Definition dst := name_span "dst".
Definition src := name_span "src".
Definition pkt := name_span "pkt".
Definition magic := octet "0x56" 86 eq_refl.
Definition flags := octet "0x01" 1 eq_refl.
Definition zero := octet "0x00" 0 eq_refl.

Definition frame_byte before after i := eqb (read after i) (old (read before i)).
Definition stable before after :=
  both (equ (base after) (old (base before))) (equ (len after) (old (len before))).
Definition unchanged before after :=
  both (both (stable before after) (rd after)) (wr after).

Definition inhabited :=
  let property := both (both (rw s) (equ (len s) (num 8))) (eqb (read s (num 0)) magic) in
  let post := expr ("exists (Span<byte> s) => " ++ text property)
    (fun e => forall _ : unit, exists witness,
       run property (bindings (set (spans e) "s" witness) (words e) (bytes e)) = true) in
  let exported := declaration "LawInhabitedByteCase" [] [] post "" (text post ++ " by InhabitedByteSpan()") in
  (fst exported, snd exported /\ forall e,
     run property (bindings (set (spans e) "s" (holdfast_d19_InhabitedByteSpan tt)) (words e) (bytes e)) = true).

Definition allocation :=
  let allocated := expr "Span.AllocZeroed(base, 8)"
    (fun e => holdfast_Span_AllocZeroed B (words e "base") (size 8)) in
  let condition := lt idx (num 8) in
  let claim := eqb (read allocated idx) zero in
  direct "LawAllocZeroedRead" [Size "base"; Size "idx"] []
    (holds (expr ("if (" ++ text condition ++ ") " ++ text claim ++ " else true")
      (fun e => if run condition e then run claim e else true))) "".

Definition write_at (i : term U) :=
  (text (read s i) ++ " = val;",
   expr "s" (fun e => holdfast_Span_Write B (run s e) (run i e) (bytes e "val"))).

Definition same_index :=
  let '(step, after) := write_at idx in
  let post := both (eqb (read after idx) (byte "val")) (equ (base after) (old (base s))) in
  direct "LawReadOverWriteSame" [Ref "s"; Size "idx"; Byte "val"]
    [holds (both (rw s) (lt idx (len s)))]
    (holds (both (both (both post (equ (len after) (old (len s)))) (rd after)) (wr after))) step.

Definition other_index (target : term U) :=
  let i := word "writeIdx" in
  let j := word "readIdx" in
  let '(step, after) := write_at target in
  let ranges := both (both (rw s) (lt i (len s))) (lt j (len s)) in
  direct "LawReadOverWriteOther" [Ref "s"; Size "writeIdx"; Size "readIdx"; Byte "val"]
    [holds (both ranges (binary " != " (holdfast_int_ne 4) i j))]
    (holds (both (eqb (read after i) (byte "val")) (frame_byte s after j))) step.

Definition fill_span (start count : term U) (value : term B) :=
  expr "s" (fun e => holdfast_Span_Fill B (run s e) (run start e) (run count e) (run value e)).

Definition fill_loop :=
  let bound := word "bound" in
  let after := fill_span (num 0) bound (byte "fillByte") in
  let exported := direct "LawLoopFramePreservesDisjointSuffix" [Ref "s"; Size "bound"; Size "frameIdx"; Byte "fillByte"]
    [holds (rw s); holds (le bound (len s)); holds (between bound frame (len s))]
    (holds (both (unchanged s after) (frame_byte s after frame)))
    ("foreach (let i in 0..bound) invariant i <= bound invariant " ++ text (rw s) ++
     " && " ++ text (stable s s) ++ " invariant " ++ text (frame_byte s s frame) ++
     " decreases bound - i { s[i] = fillByte; }") in
  (fst exported, snd exported /\ forall e,
    run (rw s) e = true -> run (le bound (len s)) e = true ->
    run (between bound frame (len s)) e = true ->
    let steps := A.Loop.indices (run bound e) in
    let final := A.write_range (bytes e "fillByte") (run s e) steps in
    A.Loop.trace (run s e) (run bound e) (bytes e "fillByte") (size 0) (run s e) steps /\
    A.invariant (run s e) final /\
    (forall i, holdfast_Span_Read B final i = holdfast_Span_Read B (run after e) i) /\
    holdfast_Span_Read B final (run frame e) = run (read s frame) e).

Theorem fill_loop_witness : snd fill_loop.
Proof.
  split; [intro; exact holdfast_d24_LawLoopFramePreservesDisjointSuffix |].
  intros e rights fits outside steps final.
  destruct (A.Loop.loop_annotations (run s e) (words e "bound") (bytes e "fillByte")
    (holdfast_and_left _ _ rights) (holdfast_and_right _ _ rights) fits) as [trace [meta same]].
  split; [exact trace |]. split; [exact meta |]. split; [exact same |].
  unfold final, steps. rewrite same.
  pose proof (holdfast_d24_LawLoopFramePreservesDisjointSuffix
    (run s e) (words e "bound") (run frame e) (bytes e "fillByte") rights fits outside) as post.
  exact (holdfast_int_eq_true 0 _ _ (holdfast_and_right _ _ post)).
Qed.

Definition fill_command (start count : term U) (value : term B) :=
  ("s.Fill(" ++ text start ++ ", " ++ text count ++ ", " ++ text value ++ ");",
   fill_span start count value).

Definition fill_frame :=
  let val := byte "fillVal" in
  let '(step, after) := fill_command (num 2) (num 4) val in
  let first := both (frame_byte s after (num 1)) (eqb (read after (num 2)) val) in
  direct "LawFillAndFrame" [Ref "s"; Size "frameIdx"; Byte "fillVal"]
    [holds (both (rw s) (ge (len s) (num 8))); holds (between (num 6) frame (len s))]
    (holds (both (both first (eqb (read after (num 5)) val)) (frame_byte s after frame))) step.

Definition symbolic_fill :=
  let count := word "count" in
  let i := word "i" in
  let '(step, after) := fill_command (num 4) count (octet "0" 0 eq_refl) in
  direct "LawSymbolicFillFrame" [Ref "s"; Size "count"; Size "i"]
    [holds (rw s); holds (both (le count billion) (le (add (num 4) count) (len s)));
     holds (between upper i (len s))]
    (equal (read after i) (read (old s) i)) step.

Definition slice_metadata :=
  let sub := expr "sub" (fun e => holdfast_Span_Slice B (run s e) (size 4) (size 3)) in
  let valid := both (both (rd s) (le (base s) base_limit)) (ge (len s) (num 8)) in
  let metadata := both (equ (base sub) (add (base s) (num 4))) (equ (len sub) (num 3)) in
  let rights := both (both metadata (rd sub)) (binary " == " holdfast_eq_bool (wr sub) (wr s)) in
  let post := both rights (eqb (read sub idx) (read s (add (num 4) idx))) in
  let step := "let sub = s.Slice(4, 3)" in
  declaration "LawSliceMetadataAndRead" [Shared "s"; Size "idx"]
    [holds (both valid (lt idx (num 3)))] (holds (renamed post (step ++ " in " ++ text post)))
    (step ++ ";") (text post).

Definition invalidate :=
  let ro := expr "ro" (fun e => holdfast_Span_ReadOnly B (run s e)) in
  let inv := expr "inv" (fun e => holdfast_Span_Invalidate B (run s e)) in
  let rights := both (both (both (rd ro) (neg (wr ro))) (neg (rd inv))) (neg (wr inv)) in
  let x := "let ro = s.ReadOnly()" in
  let y := "let inv = s.Invalidate()" in
  declaration "LawReadOnlyAndInvalidate" [Shared "s"] [holds (rw s)]
    (holds (renamed rights (x ++ " in " ++ y ++ " in " ++ text rights)))
    (x ++ "; " ++ y ++ ";") (text rights).

Definition copy (d p : Span) count :=
  let view x := holdfast_Span_Slice B x (size 4) count in
  holdfast_Span_Restore B d (holdfast_Span_CopyPrefix B (view d) (view p) count).

Definition disjoint_copy :=
  let after := expr "dst" (fun e => copy (run dst e) (run src e) (size 2)) in
  let same := both (stable dst after) (frame_byte dst after (num 3)) in
  let copied i := eqb (read after (num i)) (read src (num i)) in
  direct "LawDisjointCopyAndFrame" [Ref "dst"; Shared "src"; Size "frameIdx"]
    [holds (both (rw dst) (rd src)); holds (both (ge (len dst) (num 8)) (ge (len src) (num 6)));
     holds (disjoint dst src); holds (between (num 6) frame (len dst))]
    (holds (both (both (both same (copied 4)) (copied 5)) (frame_byte dst after frame)))
    "var dstSub = dst.Slice(4, 2); let srcSub = src.Slice(4, 2); dstSub.CopyPrefix(srcSub, 2);".

Definition capacity label count :=
  let after := expr "s" (fun e => holdfast_d30_PrepareSliceHeader_post_dst (run s e)) in
  let view := expr "roView" (fun e => holdfast_d30_PrepareSliceHeader (run s e)) in
  let pre := both (rw s) (equ (len s) count) in
  let unchanged_length := equ (len after) count in
  let header x := both (both x (eqb (read after (num 0)) magic)) (eqb (read after (num 3)) flags) in
  let assertion := header (both (both unchanged_length (equ (len view) (num 4))) (neg (wr view))) in
  let exported := declaration ("LawCapacityInvariance" ++ label) [Ref "s"]
    [holds pre] (holds (header unchanged_length)) "let roView = PrepareSliceHeader(ref s);" (text assertion) in
  (fst exported, snd exported /\ forall e, run pre e = true -> run assertion e = true).

Lemma capacity_proof label token (n : U) :
  holdfast_int_ge 4 n (size 8) = true ->
  (forall d, ((holdfast_Span_CanRead B d && holdfast_Span_CanWrite B d) &&
              holdfast_int_eq 4 (holdfast_Span_Length B d) n) = true ->
    let after := holdfast_d30_PrepareSliceHeader_post_dst d in
    (holdfast_int_eq 4 (holdfast_Span_Length B after) n &&
     holdfast_int_eq 0 (holdfast_Span_Read B after (size 0)) (byte_value 86) &&
     holdfast_int_eq 0 (holdfast_Span_Read B after (size 3)) (byte_value 1)) = true) ->
  snd (capacity label (literal token n)).
Proof.
  intros enough witness. split; [intro; exact witness |].
  intros e requires. pose (d := run s e).
  pose proof (witness d requires) as post.
  apply andb_true_iff in post as [post last_byte]. apply andb_true_iff in post as [length first_byte].
  change ((holdfast_Span_CanRead B d && holdfast_Span_CanWrite B d) &&
          holdfast_int_eq 4 (holdfast_Span_Length B d) n = true) in requires.
  apply andb_true_iff in requires as [rights count]. apply andb_true_iff in rights as [r w].
  apply holdfast_int_eq_true in count. rewrite <- count in enough.
  apply holdfast_and_intro; [|exact last_byte]. apply holdfast_and_intro; [|exact first_byte].
  apply holdfast_and_intro; [|exact (holdfast_d30_PrepareSliceHeader_ensures_2 d r w enough)].
  apply holdfast_and_intro; [exact length |].
  apply holdfast_int_eq_of_eq. exact (holdfast_d30_PrepareSliceHeader_ensures_1 d r w enough).
Qed.

Definition span_laws :=
  [inhabited; allocation; same_index; other_index (word "writeIdx"); fill_loop;
   fill_frame; symbolic_fill; slice_metadata; invalidate; disjoint_copy;
   capacity "Small" (num 8); capacity "Large" billion].

Theorem span_witnesses : Forall snd span_laws.
Proof.
  repeat apply Forall_cons; try apply Forall_nil.
  - split; [intro; exact holdfast_d20_LawInhabitedByteCase | intro; reflexivity].
  - intro. exact holdfast_d21_LawAllocZeroedRead.
  - intro. exact holdfast_d22_LawReadOverWriteSame.
  - intro. exact holdfast_d23_LawReadOverWriteOther.
  - exact fill_loop_witness.
  - intro. exact holdfast_d25_LawFillAndFrame.
  - intro. exact holdfast_d26_LawSymbolicFillFrame.
  - intro. exact holdfast_d27_LawSliceMetadataAndRead.
  - intro. exact holdfast_d28_LawReadOnlyAndInvalidate.
  - intro. exact holdfast_d29_LawDisjointCopyAndFrame.
  - apply capacity_proof; [reflexivity | exact holdfast_d40_LawCapacityInvarianceSmall].
  - apply capacity_proof; [reflexivity | exact holdfast_d41_LawCapacityInvarianceLarge].
Qed.

(* The proof blocks call the validator on known headers. The exported proof
   types substitute the selected branch's destination, including the known
   header bytes. Check the exported type and derive each verdict from
   its premises via the [classifier](packet_source_correspondence.v). *)
Definition scrub := expr "dst" (fun e => holdfast_Span_Fill B (run dst e) (size 0) (size 8) (run zero e)).

Definition accepted_destination (count : nat) (raw checksum : term B) :=
  expr "dst" (fun e =>
    let put d n b := holdfast_Span_Write B d (size n) (run b e) in
    let header := put (put (put (put (run scrub e) 0 magic) 1 raw) 2 checksum) 3 flags in
    copy header (run pkt e) (size count)).

Module C := PacketSourceCorrespondence.
Local Abbreviation validate := holdfast_d54_PrepareAndValidatePacket.
Local Abbreviation length := (holdfast_Span_Length B).
Local Abbreviation value := C.read_byte.

Definition observation d p expected :=
  C.observe (validate d p) = expected /\
  holdfast_d44_SpecPacketValid d p = match expected with C.Accepted _ => true | _ => false end.

Lemma classify_observation d p expected :
  holdfast_Span_CanRead B d = true -> holdfast_Span_CanWrite B d = true ->
  holdfast_Span_CanRead B p = true -> C.classify d p = expected -> observation d p expected.
Proof.
  intros r w t verdict. unfold observation.
  rewrite <- verdict, <- (C.validator_exit_matches_classifier d p r w t).
  unfold holdfast_d44_SpecPacketValid.
  rewrite <- (holdfast_d54_PrepareAndValidatePacket_ensures_9 d p r w t).
  destruct (validate d p) as [[[] | [[] | [[] | []]]] | [count view]]; split; reflexivity.
Qed.

Local Abbreviation destination := holdfast_d54_PrepareAndValidatePacket_post_dst.

Definition copied_state d p count :=
  let cleared := holdfast_Span_Fill B d (size 0) (size 8) (byte_value 0) in
  let put prior n := holdfast_Span_Write B prior (size n) (value p n) in
  copy (put (put (put (put cleared 0) 1) 2) 3) p count.

Definition post_state d p outcome :=
  match outcome with
  | C.FramingShort => d
  | C.Accepted n => copied_state d p n
  | _ => holdfast_Span_Fill B d (size 0) (size 8) (byte_value 0)
  end.

Definition payload d n := holdfast_Span_ReadOnly B (holdfast_Span_Slice B d (size 4) n).

Theorem scenario_execution d p :
  destination d p = post_state d p (C.classify d p) /\
  match C.classify d p with
  | C.Accepted n => validate d p = inr (n, payload (destination d p) n)
  | _ => True
  end.
Proof.
  let cleared := constr:(post_state d p C.BadMagicOrFlags) in
  let count := constr:(C.payload_length p) in
  let copied := constr:(copied_state d p count) in
  let framing := constr:(C.bad_framing d p) in
  let header := constr:(C.bad_header p) in
  let extent := constr:(C.bad_length d p) in
  let check := constr:(C.bad_checksum p) in
  let after := constr:(if framing then d else if header then cleared else
                       if extent then cleared else if check then cleared else copied) in
  let result := constr:(if framing then inl (holdfast_d1_ValidationError_FramingShort tt)
                        else if header then inl (holdfast_d2_ValidationError_BadMagicOrFlags tt)
                        else if extent then inl (holdfast_d3_ValidationError_LengthOutOfBounds tt)
                        else if check then inl (holdfast_d4_ValidationError_ChecksumRejected tt)
                        else inr (count, payload copied count)) in
  change (after = post_state d p (C.classify d p) /\
          match C.classify d p with
          | C.Accepted n => result = inr (n, payload after n)
          | _ => True
          end);
  unfold C.classify;
  destruct framing; [repeat split |]; destruct header; [repeat split |];
  destruct extent; [repeat split |]; destruct check; repeat split.
Qed.

Definition view := name_span "payloadView".
Definition inspect_view e d n v assertion :=
  run assertion (bindings (set (set (spans e) "dst" d) "payloadView" v)
    (set (words e) "copied" n) (bytes e)) = true.

Record scenario := expect {
  claim : string;
  verdict : C.packet_exit;
  view_assertion : term bool
}.

Definition rejected exit :=
  let reason := match exit with
    | C.FramingShort => "FramingShort" | C.BadMagicOrFlags => "BadMagicOrFlags"
    | C.LengthOutOfBounds => "LengthOutOfBounds" | C.ChecksumRejected => "ChecksumRejected"
    | C.Accepted _ => ""
    end in
  expect (P.rejected reason) exit (literal "false" false).

Definition accepted count (check_base : bool) (reads : list (nat * string)) :=
  let n := num count in
  let copied := equ (word "copied") n in
  let start := if check_base then both copied (equ (base view) (add (base dst) (num 4))) else copied in
  let rights := both (both (both start (equ (len view) n)) (rd view)) (neg (wr view)) in
  let assertion := fold_left (fun a op => both a (eqb (read view (num (fst op))) (byte (snd op)))) reads rights in
  expect ("SpecPacketValid(in old(dst), in pkt) && match (outcome) {" ++
          " Ok(ValidatedPacket(copied, payloadView)) => " ++ text assertion ++ ", Err(_) => false }")
    (C.Accepted (size count)) assertion.

(* Interpret each scenario on a supplied implementation, including the
   validity predicate used by the erased assertions. *)
Record implementation := implements {
  invoke : Span -> Span -> holdfast_Result holdfast_d5_ValidatedPacket holdfast_d0_ValidationError;
  post_dst : Span -> Span -> Span;
  valid : Span -> Span -> bool
}.

Definition original := implements validate destination holdfast_d44_SpecPacketValid.

Definition scenario_holds code e spec after :=
  let d := run dst e in
  let p := run pkt e in
  (C.observe (invoke code d p) = verdict spec /\
   valid code d p = match verdict spec with C.Accepted _ => true | _ => false end) /\
  post_dst code d p = run after e /\
  match invoke code d p with
  | inl _ => True
  | inr (n, v) => inspect_view e (post_dst code d p) n v (view_assertion spec)
  end.

Lemma prove_scenario e spec after :
  let d := run dst e in
  let p := run pkt e in
  holdfast_Span_CanRead B d = true -> holdfast_Span_CanWrite B d = true ->
  holdfast_Span_CanRead B p = true ->
  C.classify d p = verdict spec ->
  post_state d p (verdict spec) = run after e ->
  match verdict spec with
  | C.Accepted n => inspect_view e (run after e) n (payload (run after e) n) (view_assertion spec)
  | _ => True
  end -> scenario_holds original e spec after.
Proof.
  intros d p rd wr rp classified same checked.
  pose proof (classify_observation d p _ rd wr rp classified) as observed.
  destruct (scenario_execution d p) as [post result].
  rewrite classified in post, result. rewrite same in post.
  split; [exact observed |]. split; [exact post |].
  change (match validate d p with
          | inl _ => True
          | inr (n, v) => inspect_view e (destination d p) n v (view_assertion spec)
          end).
  destruct observed as [seen _]. destruct (verdict spec);
    try (destruct (validate d p) as [err|[n v]]; [exact I | discriminate seen]).
  now rewrite result, post.
Qed.

Definition packet code name params pre spec after (post : term Span -> term bool) :=
  let exported := direct name ([Ref "dst"; Shared "pkt"] ++ params)%list pre (holds (post after))
    ("let outcome = PrepareAndValidatePacket(ref dst, in pkt); assert " ++ claim spec ++ ";") in
  (fst exported, snd exported /\ forall e,
     fold_right (fun x rest => run x e -> rest) (scenario_holds code e spec after) pre).

Definition incoming minimum := holds (both (rd pkt) (ge (len pkt) (num minimum))).
Definition separate := holds (disjoint dst pkt).
Definition enough := holds (both (rw dst) (ge (len dst) (num 8))).
Definition bounded := holds (both (both (rw dst) (le (base dst) base_limit)) (ge (len dst) (num 8))).
Definition suffix := holds (between (num 8) frame (len dst)).
Definition is_byte d n b := eqb (read d (num n)) b.
Definition header_len raw := holds (both (both (is_byte pkt 0 magic) (is_byte pkt 1 raw)) (is_byte pkt 3 flags)).
Definition two_bytes d := both (is_byte d 4 (byte "b0")) (is_byte d 5 (byte "b1")).
Definition framed after post := both post (frame_byte dst after frame).
Definition check_byte := read pkt (num 2).
Definition seed := octet "0x5A" 90 eq_refl.
Definition max_payload := octet "0x04" 4 eq_refl.
Definition view_bytes := [(0, "b0"); (1, "b1")].

Definition empty_packet code :=
  let after := accepted_destination 0 zero seed in
  let header d p := both (both (both p (is_byte d 1 zero)) (is_byte d 2 seed)) (is_byte d 3 flags) in
  packet code "ValidateEmptyPacketOk" [Size "frameIdx"]
    [bounded; incoming 4; separate; holds (header pkt (is_byte pkt 0 magic)); suffix]
    (accepted 0 true []) after
    (fun d => let first := header d (both (unchanged dst d) (is_byte d 0 magic)) in
      framed d (both (both first (is_byte d 4 zero)) (is_byte d 7 zero))).

Definition full_packet code :=
  let raw := max_payload in
  let sum := xor (xor (xor (byte "b0") (byte "b1")) (byte "b2")) (byte "b3") in
  let check := group (xor (group (xor seed raw)) (group sum)) in
  let after := accepted_destination 4 raw check in
  let last d x := both (both x (is_byte d 6 (byte "b2"))) (is_byte d 7 (byte "b3")) in
  packet code "ValidateFullPacketOk" [Byte "b0"; Byte "b1"; Byte "b2"; Byte "b3"; Size "frameIdx"]
    [bounded; incoming 8; separate; header_len raw; holds (last pkt (two_bytes pkt));
     equal check_byte check; suffix]
    (accepted 4 true (view_bytes ++ [(2, "b2"); (3, "b3")])) after
    (fun d => let first := both (both (stable dst d) (is_byte d 4 (byte "b0"))) (is_byte d 5 (byte "b1")) in
      framed d (last d first)).

Definition partial_packet code (accepts : bool) :=
  let raw := octet "0x02" 2 eq_refl in
  let check := group (xor (group (xor seed raw)) (group (xor (byte "b0") (byte "b1")))) in
  let condition := if accepts then equal check_byte check
    else holds (binary " != " (holdfast_int_ne 0) check_byte check) in
  let params := [Byte "b0"; Byte "b1"; Size "frameIdx"] in
  let pre := [enough; incoming 6; separate; header_len raw; holds (two_bytes pkt); condition; suffix] in
  if accepts then
    let after := accepted_destination 2 raw check in
    packet code "ValidatePartialPacketScrubsStaleAndTrailingBytes" params pre (accepted 2 false view_bytes) after
      (fun d => framed d (both (both (two_bytes d) (is_byte d 6 zero)) (is_byte d 7 zero)))
  else
    packet code "RejectChecksumScrubsDestinationAndRestores" params pre (rejected C.ChecksumRejected) scrub
      (fun d => let meta := both (stable dst d) (wr d) in
        let cleared n := is_byte d n zero in
        framed d (both (both (both (both meta (cleared 0)) (cleared 4)) (cleared 5)) (cleared 7))).

Definition short_packet code :=
  packet code "RejectFramingShort" [Size "idx"]
    [holds (rw dst); holds (both (rd pkt) (lt (len pkt) (num 4))); holds (lt idx (len dst))]
    (rejected C.FramingShort) dst (fun d => both (both (stable dst d) (wr d)) (frame_byte dst d idx)).

Definition bad_magic code :=
  let bad := binary " != " (holdfast_int_ne 0) (read pkt (num 0)) magic in
  packet code "RejectBadMagic" [Size "frameIdx"] [enough; incoming 4; separate; holds bad; suffix]
    (rejected C.BadMagicOrFlags) scrub (fun d => framed d (both (is_byte d 0 zero) (is_byte d 7 zero))).

Definition bad_length code :=
  let large_count := binary " > " (holdfast_int_gt 0) (read pkt (num 1)) max_payload in
  let bad := both (both (is_byte pkt 0 magic) (is_byte pkt 3 flags)) large_count in
  packet code "RejectLengthOutOfBounds" [Size "frameIdx"] [enough; incoming 4; separate; holds bad; suffix]
    (rejected C.LengthOutOfBounds) scrub (fun d =>
      let first := both (equ (len d) (old (len dst))) (is_byte d 0 zero) in
      framed d (both first (is_byte d 7 zero))).

Definition packet_laws code :=
  [empty_packet code; full_packet code; partial_packet code true; short_packet code;
   bad_magic code; bad_length code; partial_packet code false].

Lemma not_short x y : holdfast_int_ge 4 x y = true -> holdfast_int_lt 4 x y = false.
Proof.
  intros geq. destruct (holdfast_int_lt 4 x y) eqn:h; [|reflexivity].
  exact (holdfast_int_lt_le_contra _ 4 _ _ h geq).
Qed.

Lemma frame_ok d p n :
  holdfast_int_ge 4 (length d) (size 8) = true ->
  holdfast_int_ge 4 (length p) n = true ->
  holdfast_int_ge 4 n (size 4) = true ->
  holdfast_Span_Disjoint B d p = true -> C.bad_framing d p = false.
Proof.
  intros hd hp hn sep. unfold C.bad_framing.
  rewrite (not_short _ _ hd), (not_short (length p) (size 4)), sep; [reflexivity |].
  exact (holdfast_int_le_trans 4 _ n _ hn hp).
Qed.

Lemma length_ok d p n :
  holdfast_int_ge 4 (length d) (size 8) = true ->
  holdfast_int_ge 4 (length p) (size (4 + n)) = true ->
  value p 1 = byte_value n -> (n = 0 \/ n = 2 \/ n = 4) -> C.bad_length d p = false.
Proof.
  intros hd hp h [-> | [-> | ->]]; unfold C.bad_length, C.payload_length; rewrite h;
    match type of hp with holdfast_int_ge _ _ ?m = true =>
      change (holdfast_int_gt 4 m (length p) || holdfast_int_gt 4 m (length d) = false);
      change (holdfast_int_lt 4 (length p) m || holdfast_int_lt 4 (length d) m = false);
      rewrite (not_short _ _ hp), (not_short (length d) m); [reflexivity |];
      exact (holdfast_int_le_trans 4 m (size 8) _ eq_refl hd)
    end.
Qed.

Lemma header_ok p : value p 0 = byte_value 86 -> value p 3 = byte_value 1 -> C.bad_header p = false.
Proof. intros a b. unfold C.bad_header. rewrite a, b. reflexivity. Qed.

Local Abbreviation bx := (holdfast_int_xor 0).
Lemma checksum_two p : value p 1 = byte_value 2 ->
  C.bad_checksum p = holdfast_int_ne 0
    (bx (bx (byte_value 90) (byte_value 2)) (bx (value p 4) (value p 5))) (value p 2).
Proof.
  intro h. unfold C.bad_checksum, C.payload_length. cbn [C.prefix_checksum]. rewrite h.
  rewrite <- holdfast_int_xor_assoc. reflexivity.
Qed.

Lemma checksum_four p : value p 1 = byte_value 4 ->
  C.bad_checksum p = holdfast_int_ne 0
    (bx (bx (byte_value 90) (byte_value 4)) (bx (bx (bx (value p 4) (value p 5)) (value p 6)) (value p 7)))
    (value p 2).
Proof.
  intro h. unfold C.bad_checksum, C.payload_length. cbn [C.prefix_checksum]. rewrite h.
  rewrite <- !holdfast_int_xor_assoc. reflexivity.
Qed.

Local Ltac open_scenario :=
  intro;
  cbv beta iota zeta delta [fold_right run holds both rw rd wr len name_span pkt dst equ eqb binary ge lt
    literal num read is_byte byte word group renamed equal octet zero magic flags max_payload seed
    separate disjoint xor attribute bounded incoming enough header_len two_bytes check_byte];
  intros;
  repeat match goal with
  | h : holdfast_and _ _ = true |- _ =>
    let a := fresh "part" in let b := fresh "part" in
    pose proof (holdfast_and_left _ _ h) as a; pose proof (holdfast_and_right _ _ h) as b; clear h
  | h : holdfast_int_eq 0 _ _ = true |- _ => apply holdfast_int_eq_true in h
  end;
  apply prove_scenario; cbn [verdict accepted rejected run dst pkt name_span];
    [assumption | assumption | assumption | unfold C.classify |
     cbv beta iota zeta delta [post_state copied_state C.read_byte];
     repeat match goal with h : holdfast_Span_Read _ _ _ = _ |- _ => rewrite h end;
     reflexivity |
     try exact I; unfold inspect_view;
     cbv beta iota zeta delta [view_assertion accepted view_bytes List.app fold_left fst snd
       run both binary eqb equ add base len rd wr neg attribute read name_span byte word view dst num literal];
     repeat first [assumption | apply holdfast_and_intro];
     first [reflexivity | apply holdfast_int_eq_of_eq; first [reflexivity | assumption]]].

Local Ltac framed_packet :=
  open_scenario;
  match goal with h : holdfast_int_ge 4 (length (spans _ "pkt")) ?n = true |- _ =>
    rewrite (frame_ok _ _ n); [|assumption | exact h | reflexivity | assumption]
  end.

Local Ltac good_packet n :=
  framed_packet; rewrite header_ok; [|assumption | assumption];
  rewrite (length_ok _ _ n); [|assumption |
    match goal with hp : holdfast_int_ge 4 (length (spans _ "pkt")) _ = true |- _ => exact hp end |
    assumption | first [left; reflexivity | right; left; reflexivity | right; right; reflexivity]].

Theorem packet_witnesses : Forall snd (packet_laws original).
Proof.
  repeat apply Forall_cons; try apply Forall_nil.
  - split; [intro; exact holdfast_d71_ValidateEmptyPacketOk |].
    good_packet 0.
    unfold C.bad_checksum, C.payload_length. cbn [C.prefix_checksum].
    match goal with h : holdfast_Span_Read _ _ (size 1) = _,
                    k : holdfast_Span_Read _ _ (size 2) = _ |- _ =>
      unfold C.read_byte; rewrite h, k; reflexivity end.
  - split; [intro; exact holdfast_d72_ValidateFullPacketOk |].
    good_packet 4. rewrite checksum_four; [|assumption].
    unfold C.payload_length, C.read_byte.
    repeat match goal with h : holdfast_Span_Read _ _ _ = _ |- _ => rewrite h end.
    unfold holdfast_int_ne. rewrite holdfast_int_eq_refl. reflexivity.
  - split; [intro; exact holdfast_d73_ValidatePartialPacketScrubsStaleAndTrailingBytes |].
    good_packet 2. rewrite checksum_two; [|assumption].
    unfold C.payload_length, C.read_byte.
    repeat match goal with h : holdfast_Span_Read _ _ _ = _ |- _ => rewrite h end.
    unfold holdfast_int_ne. rewrite holdfast_int_eq_refl. reflexivity.
  - split; [intro; exact holdfast_d74_RejectFramingShort |].
    open_scenario. unfold C.bad_framing.
    match goal with h : holdfast_int_lt _ (length _) _ = true |- _ =>
      rewrite h, orb_true_r; reflexivity end.
  - split; [intro; exact holdfast_d75_RejectBadMagic |].
    framed_packet. unfold C.bad_header, C.read_byte.
    match goal with h : holdfast_int_ne 0 _ _ = true |- _ =>
      change (byte_value 86) with (C.byte_literal 86) in h; rewrite h; reflexivity end.
  - split; [intro; exact holdfast_d76_RejectLengthOutOfBounds |].
    framed_packet. rewrite header_ok; [|assumption | assumption].
    unfold C.bad_length, C.payload_length, C.read_byte.
    match goal with h : holdfast_int_gt 0 ?x _ = true |- _ =>
      pose proof (holdfast_int_from_lt_mono 0 4 (byte_value 4) x eq_refl eq_refl eq_refl h) as bound;
      change (holdfast_int_gt 4 (holdfast_int_from 0 4 x) (size 4) = true) in bound;
      rewrite bound; reflexivity end.
  - split; [intro; exact holdfast_d77_RejectChecksumScrubsDestinationAndRestores |].
    good_packet 2. rewrite checksum_two; [|assumption].
    unfold C.read_byte.
    repeat match goal with h : holdfast_Span_Read _ _ _ = _ |- _ => rewrite h end.
    match goal with h : holdfast_int_ne 0 _ _ = true |- _ =>
      unfold holdfast_int_ne; rewrite (holdfast_int_eq_sym_false _ _ _ (holdfast_int_ne_false _ _ _ h));
      reflexivity end.
Qed.

Definition laws code := (span_laws ++ packet_laws code)%list.

Definition check rows := P.ordered (filter P.theorem_row rows) (map fst (laws original)).
Definition reconstructed_for rows code :=
  Forall2 (fun row d => P.matches row (fst d) = true /\ snd d) (filter P.theorem_row rows) (laws code).
Definition reconstructed rows := reconstructed_for rows original.

Lemma match_witnesses rows (ds : list (P.item * Prop)) :
  P.ordered rows (map fst ds) = true -> Forall snd ds ->
  Forall2 (fun row d => P.matches row (fst d) = true /\ snd d) rows ds.
Proof.
  revert rows. induction ds as [|d ds IH]; intros [|row rows]; cbn [map P.ordered]; try discriminate.
  - constructor.
  - rewrite andb_true_iff. intros [match_d rest] proofs. inversion proofs; subst.
    constructor; [now split | now apply IH].
Qed.

Theorem check_sound rows : check rows = true -> reconstructed rows.
Proof.
  intro parsed. apply match_witnesses; [exact parsed |].
  apply Forall_app. split; [exact span_witnesses | exact packet_witnesses].
Qed.

(* A write to the read index parses as a well-formed statement. The same
   postcondition now fails on a pair of distinct initialized bytes. *)
Definition wrong_target := other_index (word "readIdx").
Definition example_span := holdfast_Span_AllocZeroed B (size 0) (size 8).
Definition example_byte := byte_value 1.
Definition example_env := bindings (fun _ => example_span) (fun _ => size 0) (fun _ => example_byte).

Theorem law_controls :
  List.length (laws original) = 19 /\ ~ snd wrong_target.
Proof.
  split; [reflexivity |]. intro witness.
  specialize (witness example_env example_span (size 0) (size 1) example_byte eq_refl).
  vm_compute in witness. discriminate.
Qed.

(* Keep the destination, count, verdict and permissions fixed and swap only
   the two reads in the successful assertion. *)
Theorem view_controls :
  let d := holdfast_Span_AllocZeroed B (size 0) (size 9) in
  let p := holdfast_d9_MakePacket8 (size 16) (byte_value 86) (byte_value 2) (byte_value 91)
    (byte_value 1) (byte_value 1) (byte_value 2) (byte_value 0) (byte_value 0) in
  let e := bindings (fun _ => d) (fun _ => size 8)
    (set (fun _ => byte_value 2) "b0" (byte_value 1)) in
  match validate d p with
  | inl _ => False
  | inr (n, v) =>
      let passes ops := inspect_view e (destination d p) n v (view_assertion (accepted 2 false ops)) in
      passes view_bytes /\ ~ passes [(1, "b0"); (0, "b1")]
  end.
Proof. vm_compute. split; [reflexivity | discriminate]. Qed.

End PacketLaws.
