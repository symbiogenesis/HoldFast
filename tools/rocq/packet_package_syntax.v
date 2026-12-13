(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Strings.Ascii Strings.String Arith.PeanoNat Bool.Bool Lists.List NArith.NArith.
Require Import packet_authored_core.
Import ListNotations PacketAuthoredCore.GuardSyntax.

(* Bounded whole-file recognizer for the [packet pilot](../../examples/first_slice.hf).
   Rows are hints from the frontend. Reconstruct the source from the module,
   gaps and the exact rows before using them to identify declarations. *)
Module PacketPackageSyntax.

Local Open Scope string_scope.
Local Open Scope nat_scope.

Definition whitespace (b : nat) : bool :=
  match b with 9 | 10 | 13 | 32 => true | _ => false end.

(* Accept leading line comments only before the module. A delimiter inside
   a comment cannot supply any part of the module or the first declaration. *)
Fixpoint after_banner (comment : bool) (bs : list nat) : list nat :=
  match bs with
  | [] => []
  | b :: rest =>
    if comment then after_banner (negb (Nat.eqb b 10)) rest else
    if whitespace b then after_banner false rest else
    match b, rest with
    | 47, 47 :: tail => after_banner true tail
    | _, _ => bs
    end
  end.

Definition gap_ok (first : bool) (gap : list nat) : bool :=
  if first then
    forallb (fun b => b <? 128) gap &&
    gap_tokens (after_banner false gap) ["module"; "HoldFast"; "."; "FirstSlice"; ";"]
  else forallb whitespace gap.

Fixpoint scan (first : bool) (cursor : N) (source : list nat) (rows : list source_fragment) : bool :=
  match rows with
  | [] => negb first && forallb whitespace source
  | (start, stop, bytes) :: rest =>
    if (start <=? cursor + N.of_nat (List.length source))%N then
      let offset := N.to_nat (start - cursor) in
      let gap := firstn offset source in
      let body := skipn offset source in
      let width := List.length bytes in
      N.eqb start (cursor + N.of_nat (List.length gap)) &&
      N.eqb stop (start + N.of_nat width) &&
      gap_ok first gap &&
      same_list Nat.eqb (firstn width body) bytes &&
      scan false stop (skipn width body) rest
    else false
  end.

Inductive covers : bool -> N -> list nat -> list source_fragment -> Prop :=
| Finish : forall cursor suffix,
    forallb whitespace suffix = true ->
    covers false cursor suffix []
| Next : forall first cursor gap start stop bytes tail rest,
    start = (cursor + N.of_nat (List.length gap))%N ->
    stop = (start + N.of_nat (List.length bytes))%N ->
    gap_ok first gap = true ->
    covers false stop tail rest ->
    covers first cursor (gap ++ bytes ++ tail)%list ((start, stop, bytes) :: rest).

Lemma same_bytes (xs ys : list nat) : same_list Nat.eqb xs ys = true -> xs = ys.
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys]; simpl; try discriminate; auto.
  rewrite andb_true_iff, Nat.eqb_eq. intros [-> H]. now rewrite (IH ys H).
Qed.

Lemma scan_sound first cursor source rows :
  scan first cursor source rows = true -> covers first cursor source rows.
Proof.
  revert first cursor source. induction rows as [|[[start stop] bytes] rest IH];
    intros first cursor source.
  - destruct first; simpl; [discriminate | apply Finish].
  - cbn [scan]. destruct (start <=? cursor + N.of_nat (List.length source))%N; [|discriminate].
    repeat rewrite andb_true_iff. intros [[[[Hs He] Hgap] Hbytes] Htail].
    apply same_bytes in Hbytes. apply N.eqb_eq in Hs. apply N.eqb_eq in He.
    pose proof (IH _ _ _ Htail) as Hrest.
    pose proof (Next _ _ _ _ _ _ _ _ Hs He Hgap Hrest) as H.
    rewrite <- Hbytes in H at 1.
    rewrite !firstn_skipn in H. exact H.
Qed.

(* The other bounded parsers read the five interface declarations and the
   four outcome definitions. Check the named position of every such row here.
   For all other declarations, build the complete expected token sequence,
   including the theorem statement, proof block and each nested assertion. *)
Inductive item :=
| Parsed (signature : string) (block : bool)
| Complete (text : string).

Definition lex (s : string) := tokens (list_ascii_of_string s) [].

Definition theorem_row (row : source_fragment) :=
  same_list String.eqb (firstn 2 (tokens (map ascii_of_nat (snd row)) [])) (lex "public theorem").

Definition retained rows := filter (fun row => negb (theorem_row row)) rows.

Definition blank row := if theorem_row row then repeat 32 (List.length (snd row)) else snd row.

(* A second successful scan still permits changes to gaps and comments.
   Rebuild the exact erased bytes from the checked [packet](../../examples/first_slice.hf),
   replacing only theorem bodies, including their signatures, with spaces. *)
Fixpoint blank_theorems (cursor : N) (source : list nat) (rows : list source_fragment) :=
  match rows with
  | [] => source
  | row :: rest =>
    let '(start, stop, _) := row in
    let gap := firstn (N.to_nat (start - cursor)) source in
    let tail := skipn (N.to_nat (stop - cursor)) source in
    (gap ++ blank row ++ blank_theorems stop tail rest)%list
  end.

(* Compare one declaration at a time, keeping conversion depth bounded
   by the largest individual declaration. *)
Fixpoint check_blanks (cursor : N) (source erased : list nat) (rows : list source_fragment) :=
  match rows with
  | [] => same_list Nat.eqb erased source
  | row :: rest =>
    let '(start, stop, bytes) := row in
    let n := N.to_nat (start - cursor) in
    let body := skipn n erased in
    same_list Nat.eqb (firstn n erased) (firstn n source) &&
    same_list Nat.eqb (firstn (List.length bytes) body) (blank row) &&
    check_blanks stop (skipn (N.to_nat (stop - cursor)) source)
      (skipn (List.length bytes) body) rest
  end.

Lemma check_blanks_sound cursor source erased rows :
  check_blanks cursor source erased rows = true -> erased = blank_theorems cursor source rows.
Proof.
  revert cursor source erased. induction rows as [|[[start stop] bytes] rest IH]; intros cursor source erased.
  - apply same_bytes.
  - cbn [check_blanks blank_theorems]. repeat rewrite andb_true_iff.
    intros [[gap body] tail]. apply same_bytes in gap. apply same_bytes in body. apply IH in tail.
    rewrite <- gap, <- body, <- tail. now rewrite !firstn_skipn.
Qed.

(* The first outer closing brace or semicolon terminates the declaration.
   A definition with a match expression still needs its final semicolon. *)
Fixpoint single_declaration (block : bool) (stack ts : list string) {struct ts} : bool :=
  match ts with
  | [] => false
  | t :: rest =>
    match t with
    | "public" | "private" | "internal" | "/" => false
    | "(" => single_declaration block (")" :: stack) rest
    | "[" => single_declaration block ("]" :: stack) rest
    | "{" => single_declaration block ("}" :: stack) rest
    | ")" | "]" | "}" =>
      match stack with
      | [] => false
      | expected :: pending =>
        String.eqb t expected &&
        match t, pending with
        | "}", [] => match rest with [] => block | [";"] => negb block | _ => false end
        | _, _ => single_declaration block pending rest
        end
      end
    | ";" =>
      match stack with
      | [] => match rest with [] => negb block | _ => false end
      | "}" :: _ => single_declaration block stack rest
      | _ => false
      end
    | _ => single_declaration block stack rest
    end
  end.

Definition matches (row : source_fragment) (expected : item) : bool :=
  let '(_, _, bytes) := row in
  let ts := tokens (map ascii_of_nat bytes) [] in
  negb (whitespace (hd 32 bytes)) && negb (whitespace (last bytes 32)) &&
  forallb (fun b => b <? 128) bytes &&
  match expected with
  | Complete text => same_list String.eqb ts (lex text)
  | Parsed signature block =>
    let prefix := lex signature in
    let n := List.length prefix in
    same_list String.eqb (firstn n ts) prefix &&
    single_declaration block [] (skipn n ts)
  end.

Definition packet_arguments :=
  "byte b0, byte b1, byte b2, byte b3, byte b4, byte b5, byte b6, byte b7".

Definition make_packet := Complete
  ("public definition Span<byte> MakePacket8(usize base, " ++ packet_arguments ++
   ") => let s0 = Span.AllocZeroed(base, 8) in" ++
   " let s1 = s0.Write(0, b0) in let s2 = s1.Write(1, b1) in" ++
   " let s3 = s2.Write(2, b2) in let s4 = s3.Write(3, b3) in" ++
   " let s5 = s4.Write(4, b4) in let s6 = s5.Write(5, b5) in" ++
   " let s7 = s6.Write(6, b6) in s7.Write(7, b7);").

Definition write_packet := Complete
  ("public Unit WritePacket8(ref Span<byte> pkt, " ++ packet_arguments ++ ") ~> writes(pkt)" ++
   " requires pkt.CanRead && pkt.CanWrite && pkt.Length >= 8" ++
   " ensures pkt[0] == b0 && pkt[1] == b1 && pkt[2] == b2 && pkt[3] == b3" ++
   " ensures pkt[4] == b4 && pkt[5] == b5 && pkt[6] == b6 && pkt[7] == b7" ++
   " { pkt[0] = b0; pkt[1] = b1; pkt[2] = b2; pkt[3] = b3;" ++
   "   pkt[4] = b4; pkt[5] = b5; pkt[6] = b6; pkt[7] = b7; }").

Definition prepare_header := Complete
  ("public Span<byte> PrepareSliceHeader(ref Span<byte> dst) ~> writes(dst)" ++
   " requires dst.CanRead requires dst.CanWrite requires dst.Length >= 8" ++
   " ensures dst.Length == old(dst.Length) ensures result.Length == 4 ensures !result.CanWrite" ++
   " { foreach (let i in 0..dst.Length) invariant i <= dst.Length" ++
   " invariant dst.CanRead && dst.CanWrite && dst.Base == old(dst.Base) && dst.Length == old(dst.Length)" ++
   " decreases dst.Length - i { dst[i] = 0x00; } dst[0] = 0x56; dst[3] = 0x01;" ++
   " let roView = dst.Slice(0, 4).ReadOnly(); return roView; }").

Definition law (signature post steps assertion : string) := Complete
  ("public theorem " ++ signature ++ " ensures " ++ post ++
   " proof { " ++ steps ++ " assert " ++ assertion ++ "; }").

Definition direct (signature post steps : string) := law signature post steps post.

Definition capacity (size n : string) :=
  let len := "s.Length == " ++ n in
  let bytes := " && s[0] == 0x56 && s[3] == 0x01" in
  law ("LawCapacityInvariance" ++ size ++ "(ref Span<byte> s) requires s.CanRead && s.CanWrite && " ++ len)
      (len ++ bytes) "let roView = PrepareSliceHeader(ref s);"
      (len ++ " && roView.Length == 4 && !roView.CanWrite" ++ bytes).

Definition span_laws :=
  let witness := "exists (Span<byte> s) => s.CanRead && s.CanWrite && s.Length == 8 && s[0] == 0x56" in
  let rw := " requires s.CanRead && s.CanWrite" in
  let stable := "s.Base == old(s.Base) && s.Length == old(s.Length)" in
  let frame := " && s[frameIdx] == old(s[frameIdx])" in
  let sub := "sub.Base == s.Base + 4 && sub.Length == 3 && sub.CanRead" ++
             " && sub.CanWrite == s.CanWrite && sub[idx] == s[4 + idx]" in
  let rights := "ro.CanRead && !ro.CanWrite && !inv.CanRead && !inv.CanWrite" in
  [law "LawInhabitedByteCase()" witness "" (witness ++ " by InhabitedByteSpan()");
   direct "LawAllocZeroedRead(usize base, usize idx)"
     "if (idx < 8) Span.AllocZeroed(base, 8)[idx] == 0x00 else true" "";
   direct ("LawReadOverWriteSame(ref Span<byte> s, usize idx, byte val)" ++ rw ++ " && idx < s.Length")
     ("s[idx] == val && " ++ stable ++ " && s.CanRead && s.CanWrite") "s[idx] = val;";
   direct ("LawReadOverWriteOther(ref Span<byte> s, usize writeIdx, usize readIdx, byte val)" ++ rw ++
           " && writeIdx < s.Length && readIdx < s.Length && writeIdx != readIdx")
     "s[writeIdx] == val && s[readIdx] == old(s[readIdx])" "s[writeIdx] = val;";
   direct ("LawLoopFramePreservesDisjointSuffix(ref Span<byte> s, usize bound, usize frameIdx, byte fillByte)" ++
           rw ++ " requires bound <= s.Length requires bound <= frameIdx < s.Length")
     (stable ++ " && s.CanRead && s.CanWrite" ++ frame)
     ("foreach (let i in 0..bound) invariant i <= bound invariant s.CanRead && s.CanWrite && " ++ stable ++
      " invariant s[frameIdx] == old(s[frameIdx]) decreases bound - i { s[i] = fillByte; }");
   direct ("LawFillAndFrame(ref Span<byte> s, usize frameIdx, byte fillVal)" ++ rw ++
           " && s.Length >= 8 requires 6 <= frameIdx < s.Length")
     ("s[1] == old(s[1]) && s[2] == fillVal && s[5] == fillVal" ++ frame) "s.Fill(2, 4, fillVal);";
   direct ("LawSymbolicFillFrame(ref Span<byte> s, usize count, usize i)" ++ rw ++
           " requires count <= 1_000_000_000 && 4 + count <= s.Length requires 1_000_000_004 <= i < s.Length")
     "s[i] == old(s)[i]" "s.Fill(4, count, 0);";
   law ("LawSliceMetadataAndRead(in Span<byte> s, usize idx)" ++
        " requires s.CanRead && s.Base <= 0xFFFF_0000 && s.Length >= 8 && idx < 3")
     ("let sub = s.Slice(4, 3) in " ++ sub) "let sub = s.Slice(4, 3);" sub;
   law ("LawReadOnlyAndInvalidate(in Span<byte> s)" ++ rw)
     ("let ro = s.ReadOnly() in let inv = s.Invalidate() in " ++ rights)
     "let ro = s.ReadOnly(); let inv = s.Invalidate();" rights;
   direct ("LawDisjointCopyAndFrame(ref Span<byte> dst, in Span<byte> src, usize frameIdx)" ++
           " requires dst.CanRead && dst.CanWrite && src.CanRead requires dst.Length >= 8 && src.Length >= 6" ++
           " requires dst.Disjoint(src) requires 6 <= frameIdx < dst.Length")
     ("dst.Base == old(dst.Base) && dst.Length == old(dst.Length) && dst[3] == old(dst[3])" ++
      " && dst[4] == src[4] && dst[5] == src[5] && dst[frameIdx] == old(dst[frameIdx])")
     "var dstSub = dst.Slice(4, 2); let srcSub = src.Slice(4, 2); dstSub.CopyPrefix(srcSub, 2);";
   prepare_header; capacity "Small" "8"; capacity "Large" "1_000_000_000"].

Definition packet_law (signature post outcome : string) :=
  direct signature post ("let outcome = PrepareAndValidatePacket(ref dst, in pkt); assert " ++ outcome ++ ";").

Definition accepted (count base extra : string) :=
  "SpecPacketValid(in old(dst), in pkt) && match (outcome) { Ok(ValidatedPacket(copied, payloadView)) =>" ++
  " copied == " ++ count ++ base ++
  " && payloadView.Length == " ++ count ++ " && payloadView.CanRead && !payloadView.CanWrite" ++
  extra ++ ", Err(_) => false }".

Definition rejected (reason : string) :=
  "!SpecPacketValid(in old(dst), in pkt) && (outcome is Err(" ++ reason ++ "))".

Definition packet_laws :=
  let args := "(ref Span<byte> dst, in Span<byte> pkt, " in
  let frame := "usize frameIdx)" in
  let two := "byte b0, byte b1, " in
  let rw := " requires dst.CanRead && dst.CanWrite" in
  let bounded := rw ++ " && dst.Base <= 0xFFFF_0000" in
  let inputs := " && dst.Length >= 8 requires pkt.CanRead && pkt.Length >= " in
  let disjoint := " requires dst.Disjoint(pkt) requires " in
  let partial := args ++ two ++ frame ++ rw ++ inputs ++ "6" ++ disjoint ++
    "pkt[0] == 0x56 && pkt[1] == 0x02 && pkt[3] == 0x01 requires pkt[4] == b0 && pkt[5] == b1" ++
    " requires pkt[2] " in
  let checksum := " ((0x5A ^ 0x02) ^ (b0 ^ b1))" in
  let limit := " requires 8 <= frameIdx < dst.Length" in
  let suffix := " && dst[frameIdx] == old(dst[frameIdx])" in
  let length := "dst.Length == old(dst.Length) && " in
  let stable := "dst.Base == old(dst.Base) && " ++ length in
  let copy := "dst[4] == b0 && dst[5] == b1" in
  let base := " && payloadView.Base == dst.Base + 4" in
  let view := " && payloadView[0] == b0 && payloadView[1] == b1" in
  let error := args ++ frame ++ rw ++ inputs ++ "4" ++ disjoint in
  let zeros := "dst[0] == 0x00 && dst[7] == 0x00" ++ suffix in
  [packet_law ("ValidateEmptyPacketOk" ++ args ++ frame ++ bounded ++ inputs ++ "4" ++ disjoint ++
               "pkt[0] == 0x56 && pkt[1] == 0x00 && pkt[2] == 0x5A && pkt[3] == 0x01" ++ limit)
     (stable ++ "dst.CanRead && dst.CanWrite && dst[0] == 0x56 && dst[1] == 0x00 && dst[2] == 0x5A" ++
      " && dst[3] == 0x01 && dst[4] == 0x00 && dst[7] == 0x00" ++ suffix)
     (accepted "0" base "");
   packet_law ("ValidateFullPacketOk" ++ args ++ two ++ "byte b2, byte b3, " ++ frame ++ bounded ++
               inputs ++ "8" ++ disjoint ++ "pkt[0] == 0x56 && pkt[1] == 0x04 && pkt[3] == 0x01" ++
               " requires pkt[4] == b0 && pkt[5] == b1 && pkt[6] == b2 && pkt[7] == b3" ++
               " requires pkt[2] == ((0x5A ^ 0x04) ^ (b0 ^ b1 ^ b2 ^ b3))" ++ limit)
     (stable ++ copy ++ " && dst[6] == b2 && dst[7] == b3" ++ suffix)
     (accepted "4" base (view ++ " && payloadView[2] == b2 && payloadView[3] == b3"));
   packet_law ("ValidatePartialPacketScrubsStaleAndTrailingBytes" ++ partial ++ "==" ++ checksum ++ limit)
     (copy ++ " && dst[6] == 0x00 && dst[7] == 0x00" ++ suffix) (accepted "2" "" view);
   packet_law ("RejectFramingShort" ++ args ++ "usize idx)" ++ rw ++
               " requires pkt.CanRead && pkt.Length < 4 requires idx < dst.Length")
     (stable ++ "dst.CanWrite && dst[idx] == old(dst[idx])") (rejected "FramingShort");
   packet_law ("RejectBadMagic" ++ error ++ "pkt[0] != 0x56" ++ limit) zeros (rejected "BadMagicOrFlags");
   packet_law ("RejectLengthOutOfBounds" ++ error ++
               "pkt[0] == 0x56 && pkt[3] == 0x01 && pkt[1] > 0x04" ++ limit)
     (length ++ zeros) (rejected "LengthOutOfBounds");
   packet_law ("RejectChecksumScrubsDestinationAndRestores" ++ partial ++ "!=" ++ checksum ++ limit)
     (stable ++ "dst.CanWrite && dst[0] == 0x00 && dst[4] == 0x00 && dst[5] == 0x00 && dst[7] == 0x00" ++ suffix)
     (rejected "ChecksumRejected")].

Definition inventory :=
  ([Parsed "public union ValidationError" true; Parsed "public record ValidatedPacket" false;
    make_packet; write_packet;
    Complete "public definition Span<byte> InhabitedByteSpan() => Span.AllocZeroed(0x1000, 8).Write(0, 0x56);"] ++
   span_laws ++
   [Parsed "public definition u8 SpecPacketChecksum" false;
    Parsed "public definition Result<usize, ValidationError> SpecPacketOutcome" false;
    Parsed "public definition bool SpecPacketValid" false;
    Parsed "public definition Result<usize, ValidationError> PacketOutcome" false;
    Parsed "private Unit CopyPacketToDst" true; Parsed "private u8 ComputePacketChecksum" true;
    Parsed "public Result<ValidatedPacket<'dst>, ValidationError> PrepareAndValidatePacket" true] ++
   packet_laws)%list.

Fixpoint ordered (rows : list source_fragment) (expected : list item) : bool :=
  match rows, expected with
  | [], [] => true
  | row :: rest, decl :: tail => matches row decl && ordered rest tail
  | _, _ => false
  end.

Definition check (source : list nat) (rows : list source_fragment) : bool :=
  scan true 0%N source rows && ordered rows inventory.

Lemma ordered_sound rows expected :
  ordered rows expected = true -> Forall2 (fun row decl => matches row decl = true) rows expected.
Proof.
  revert expected. induction rows as [|row rest IH]; intros [|decl tail]; cbn [ordered]; try discriminate.
  - intros. constructor.
  - rewrite andb_true_iff. intros [H Hrest]. constructor; auto.
Qed.

Theorem check_sound source rows :
  check source rows = true ->
  covers true 0%N source rows /\ Forall2 (fun row decl => matches row decl = true) rows inventory.
Proof.
  unfold check. rewrite andb_true_iff. intros [Hscan Horder]. split.
  - now apply scan_sound.
  - now apply ordered_sound.
Qed.

End PacketPackageSyntax.

(* Resolve only the validator's reachable subprogram in the checked
   [packet file](../../examples/first_slice.hf). The same-width byte locals
   have distinct origins. Erasing their names is safe only if each consumer
   uses the right origin. The byte bounds and helper preconditions have
   separate [proofs](packet_authored_core.v). *)
Module PacketTyping.
Import PacketAuthoredCore.
Local Open Scope string_scope.
Local Open Scope nat_scope.

Inductive slot :=
| DestinationSpan (region : option string) | InputSpan
| HeaderByte (offset : nat) | PayloadSize | ComputedChecksum
| Accumulator | LoopIndex | WritableSlice | SharedSlice.

Definition representation (s : slot) : packet_type :=
  match s with
  | DestinationSpan r => BorrowedBytes "ref" r
  | InputSpan | SharedSlice => BorrowedBytes "in" None
  | WritableSlice => BorrowedBytes "ref" None
  | HeaderByte _ | ComputedChecksum | Accumulator => ByteType
  | PayloadSize | LoopIndex => SizeType
  end.

Definition context := list (string * slot).
Definition destination := DestinationSpan (Some "'dst").
Definition caller : context := [("dst", destination); ("pkt", InputSpan)].
Definition copier : context :=
  [("dst", DestinationSpan None); ("pkt", InputSpan); ("payloadLen", PayloadSize)].
Definition checksum : context :=
  [("pkt", InputSpan); ("rawLen", HeaderByte 1); ("payloadLen", PayloadSize)].

Fixpoint lookup (env : context) (x : string) : option slot :=
  match env with
  | [] => None
  | (name, s) :: more => if String.eqb name x then Some s else lookup more x
  end.

Definition slot_eq (s t : slot) : {s = t} + {s <> t}.
Proof. repeat decide equality. Defined.

(* A production records its ordered operands, any inferred local, and the
   erased instruction if this completes a runtime operation. Helpers are
   checked in their own contexts before being folded into the call sites. *)
Record operation := op {
  uses : context;
  local : option (string * slot);
  emitted : option AuthoredStep
}.

Definition bind args x t := op args (Some (x, t)) None.
Definition emit args code := op args None (Some code).
Definition use args := op args None None.

Definition resolves (env : context) (arg : string * slot) : bool :=
  match lookup env (fst arg) with
  | Some s => if slot_eq s (snd arg) then true else false
  | None => false
  end.

(* Check the arity, representations and modes of a production against
   the operation it claims. The source parser supplies operand names and
   origins. These signatures are independent of those names. *)
Definition has_signature (args : context) (result : option slot) (code : option AuthoredStep) :=
  let inputs := map snd args in
  let accepts := fun required => if list_eq_dec slot_eq inputs required then true else false in
  match result, code with
  | Some (HeaderByte _), None => accepts [InputSpan]
  | Some PayloadSize, None | Some Accumulator, None => accepts [HeaderByte 1]
  | Some LoopIndex, None => accepts []
  | Some ComputedChecksum, None => accepts (map snd checksum)
  | Some WritableSlice, None => accepts [DestinationSpan None; PayloadSize]
  | Some SharedSlice, None => accepts [InputSpan; PayloadSize]
  | None, None =>
    match inputs with
    | [LoopIndex; PayloadSize]
    | [Accumulator; Accumulator; InputSpan; LoopIndex]
    | [Accumulator]
    | [WritableSlice; SharedSlice; PayloadSize]
    | [DestinationSpan (Some "'dst"); HeaderByte _] => true
    | _ => false
    end
  | None, Some (StepCheckFraming _) => accepts [destination; InputSpan; destination; InputSpan]
  | None, Some (StepScrubWorkArea _) => accepts [destination]
  | None, Some (StepCheckHeader h) =>
    accepts [HeaderByte (header_magic_offset h); HeaderByte (header_flags_offset h)]
  | None, Some (StepCheckLength _) =>
    accepts [PayloadSize; PayloadSize; InputSpan; PayloadSize; destination]
  | None, Some (StepCheckChecksum _) => accepts [ComputedChecksum; HeaderByte 2]
  | None, Some (StepCopyPayload _) => accepts [destination; InputSpan; PayloadSize]
  | None, Some (StepReturnReadOnlyView v) =>
    view_from_dst v && view_read_only v && accepts [PayloadSize; destination; PayloadSize]
  | _, _ => false
  end.

Fixpoint infer (env : context) (ops : list operation) : bool :=
  match ops with
  | [] => true
  | ins :: rest =>
    has_signature (uses ins) (option_map snd (local ins)) (emitted ins) &&
    forallb (resolves env) (uses ins) &&
    match local ins with
    | Some (x, t) =>
      match lookup env x with
      | Some _ => false
      | None => infer ((x, t) :: env) rest
      end
    | None => infer env rest
    end
  end.

Definition arguments (env args : context) :=
  Forall (fun a => lookup env (fst a) = Some (snd a)) args.

Inductive well_typed : context -> list operation -> Prop :=
| Empty env : well_typed env []
| Statement env args code rest :
    has_signature args None code = true -> arguments env args -> well_typed env rest ->
    well_typed env (op args None code :: rest)
| FreshLocal env args x t code rest :
    has_signature args (Some t) code = true -> arguments env args -> lookup env x = None ->
    well_typed ((x, t) :: env) rest ->
    well_typed env (op args (Some (x, t)) code :: rest).

Lemma infer_sound env ops : infer env ops = true -> well_typed env ops.
Proof.
  revert env. induction ops as [|[args result code] rest IH]; intros env.
  - intros. constructor.
  - cbn [infer uses local emitted]. rewrite !andb_true_iff. intros [[S H] Hrest].
    assert (A : arguments env args).
    { apply Forall_forall. intros a Hin. apply forallb_forall with (x := a) in H; auto.
      unfold resolves in H. destruct (lookup env (fst a)) as [s|]; [|discriminate].
      destruct (slot_eq s (snd a)); [now subst | discriminate]. }
    destruct result as [[x t]|]; cbn [option_map snd] in S.
    + destruct (lookup env x) eqn:L; [discriminate |]. constructor; auto.
    + constructor; auto.
Qed.

Definition erase (ops : list operation) : list AuthoredStep :=
  flat_map (fun ins => match emitted ins with Some code => [code] | None => [] end) ops.

(* Recover the interface and contracts directly from complete rows. The
   names and modes assumed for argument resolution must agree with the
   parsed signature. All clauses are consumed before reading any body. *)
Definition requirement_eq (x y : requirement) : {x = y} + {x <> y}.
Proof. repeat decide equality. Defined.

Definition header_eq (x y : declaration_header) : {x = y} + {x <> y}.
Proof. repeat decide equality. Defined.

Definition signature vis name region result (env : context) effects :=
  PacketFunction vis name region result
    (map (fun a => (fst a, representation (snd a))) env) effects.

Definition read_function (row : source_fragment) (expected : declaration_header)
    (reqs : list requirement) (ensures : list string) : option (list string) :=
  let '(_, _, bytes) := row in
  match tokens (map ascii_of_nat bytes) [] with
  | vis :: ts =>
    match read_type ts with
    | Some (t, name :: signature_tokens) =>
      match read_signature signature_tokens with
      | Some (region, params, suffix) =>
        let '(effects, contract) :=
          match suffix with
          | "~>" :: e1 :: "(" :: x :: ")" :: "," :: e2 :: "(" :: y :: ")" :: more =>
            ([(e1, x); (e2, y)], more)
          | _ => ([], suffix)
          end in
        if header_eq (PacketFunction vis name region t params effects) expected then
          match read_contract 9 contract with
          | Some (actual, rest) =>
            if list_eq_dec requirement_eq actual reqs then
              let n := List.length ensures in
              if same_list String.eqb (firstn n rest) ensures then Some (skipn n rest) else None
            else None
          | None => None
          end
        else None
      | None => None
      end
    | _ => None
    end
  | _ => None
  end.

Definition number (s : string) : option nat :=
  if String.length s <=? 4 then
    match atom s with Some (Literal n) => Some n | _ => None end
  else None.

Definition octet (s : string) : option nat :=
  match number s with
  | Some n => if n <? 256 then Some n else None
  | None => None
  end.

Definition copy_body_ops (ts : list string) : option (list operation * (nat * nat)) :=
  match ts with
  | ["{"; "var"; target; "="; dst; "."; "Slice"; "("; d; ","; n; ")"; ";";
     "let"; source; "="; pkt; "."; "Slice"; "("; p; ","; m; ")"; ";";
     receiver; "."; "CopyPrefix"; "("; argument; ","; count; ")"; ";"; "}"] =>
    if copy_local_name target && copy_local_name source then
      match number d, number p with
      | Some i, Some j => Some (
        [bind [(dst, DestinationSpan None); (n, PayloadSize)] target WritableSlice;
         bind [(pkt, InputSpan); (m, PayloadSize)] source SharedSlice;
         use [(receiver, WritableSlice); (argument, SharedSlice); (count, PayloadSize)]], (i, j))
      | _, _ => None
      end
    else None
  | _ => None
  end.

Definition checksum_body_ops (ts : list string) : option (list operation * AuthoredChecksum) :=
  match ts with
  | ["{"; "var"; "u8"; "acc"; "="; seed; "^"; raw; ";";
     "foreach"; "("; "let"; "i"; "in"; start; ".."; bound; ")"; "{";
     "if"; "("; idx; "<"; n; ")"; "{";
     lhs; "="; rhs; "^"; pkt; "["; offset; "+"; index; "]"; ";"; "}"; "}";
     "return"; result; ";"; "}"] =>
    if String.length bound <=? 9 then
      match octet seed, number start, usize_literal bound, number offset with
      | Some s, Some i, Some limit, Some o => Some (
        [bind [(raw, HeaderByte 1)] "acc" Accumulator;
         bind [] "i" LoopIndex;
         use [(idx, LoopIndex); (n, PayloadSize)];
         use [(lhs, Accumulator); (rhs, Accumulator); (pkt, InputSpan); (index, LoopIndex)];
         use [(result, Accumulator)]], mkAuthoredChecksum s i limit o)
      | _, _, _, _ => None
      end
    else None
  | _ => None
  end.

(* A question mark captures exactly one token. Literal punctuation,
   call modes and error constructors are part of each production. *)
Fixpoint capture (pattern ts : list string) : option (list string * list string) :=
  match pattern, ts with
  | [], _ => Some ([], ts)
  | "?" :: more, word :: tail =>
    option_map (fun p => (word :: fst p, snd p)) (capture more tail)
  | expected :: more, word :: tail =>
    if String.eqb expected word then capture more tail else None
  | _, _ => None
  end.

Definition fields (a b : string) :=
  capture (PacketPackageSyntax.lex a ++ PacketPackageSyntax.lex b)%list.

Definition read_framing (ts : list string) :=
  match fields "{ if (?.Length < ? || ?.Length < ? || !?.Disjoint(?)) { return Err(FramingShort); }"
      "?.Fill(?, ?, ?);" ts with
  | Some ([d; a; p; b; x; y; dst; offset; count; value], rest) =>
    match number a, number b, number offset, number count, octet value with
    | Some s, Some t, Some i, Some n, Some v => Some (
      [emit [(d, destination); (p, InputSpan); (x, destination); (y, InputSpan)]
         (StepCheckFraming (mkAuthoredFraming s t));
       emit [(dst, destination)] (StepScrubWorkArea (mkAuthoredScrub i n v))], rest)
    | _, _, _, _, _ => None
    end
  | _ => None
  end.

Definition read_locals (ts : list string) :=
  match fields "let magic = ?[?]; let rawLen = ?[?]; let expectedChecksum = ?[?];"
      "let flags = ?[?]; let payloadLen = usize.From(?);" ts with
  | Some ([a; i; b; j; c; k; d; l; raw], rest) =>
    match number i, number j, number k, number l with
    | Some w, Some x, Some y, Some z => Some (
      [bind [(a, InputSpan)] "magic" (HeaderByte w);
       bind [(b, InputSpan)] "rawLen" (HeaderByte x);
       bind [(c, InputSpan)] "expectedChecksum" (HeaderByte y);
       bind [(d, InputSpan)] "flags" (HeaderByte z);
       bind [(raw, HeaderByte 1)] "payloadLen" PayloadSize], rest)
    | _, _, _, _ => None
    end
  | _ => None
  end.

Definition read_limits (ts : list string) :=
  match fields "if (? != ? || ? != ?) { return Err(BadMagicOrFlags); }"
      "if (? > ? || ? + ? > ?.Length || ? + ? > ?.Length) { return Err(LengthOutOfBounds); }" ts with
  | Some ([m; magic; f; flags; n; limit; src; x; p; dest; y; d], rest) =>
    match octet magic, octet flags, number limit, number src, number dest with
    | Some a, Some b, Some bound, Some i, Some j => Some (
      [emit [(m, HeaderByte 0); (f, HeaderByte 3)] (StepCheckHeader (mkAuthoredHeader 0 a 3 b));
       emit [(n, PayloadSize); (x, PayloadSize); (p, InputSpan); (y, PayloadSize); (d, destination)]
         (StepCheckLength (mkAuthoredLength 1 bound i j))], rest)
    | _, _, _, _, _ => None
    end
  | _ => None
  end.

Definition read_checksum (program : AuthoredChecksum) (ts : list string) :=
  match fields "let actualChecksum = ComputePacketChecksum(in ?, ?, ?);"
      "if (? != ?) { return Err(ChecksumRejected); }" ts with
  | Some ([p; raw; n; actual; expected], rest) =>
    Some (
      [bind [(p, InputSpan); (raw, HeaderByte 1); (n, PayloadSize)] "actualChecksum" ComputedChecksum;
       emit [(actual, ComputedChecksum); (expected, HeaderByte 2)] (StepCheckChecksum program)], rest)
  | _ => None
  end.

Definition read_copy (offsets : nat * nat) (ts : list string) :=
  match fields "?[?] = ?; ?[?] = ?; ?[?] = ?; ?[?] = ?;"
      "CopyPacketToDst(ref ?, in ?, ?);" ts with
  | Some ([d0; i; a; d1; j; b; d2; k; c; d3; l; d; dst; pkt; n], rest) =>
    match number i, number j, number k, number l with
    | Some w, Some x, Some y, Some z => Some (
      [use [(d0, destination); (a, HeaderByte 0)]; use [(d1, destination); (b, HeaderByte 1)];
       use [(d2, destination); (c, HeaderByte 2)]; use [(d3, destination); (d, HeaderByte 3)];
       emit [(dst, destination); (pkt, InputSpan); (n, PayloadSize)]
         (StepCopyPayload (mkAuthoredCopy [(w, 0); (x, 1); (y, 2); (z, 3)] (fst offsets) (snd offsets)))],
      rest)
    | _, _, _, _ => None
    end
  | _ => None
  end.

Definition read_return (ts : list string) :=
  match ts with
  | ["return"; "Ok"; "("; "ValidatedPacket"; "("; n; ","; "in"; owner; "."; "Slice"; "(";
     start; ","; count; ")"; "."; "ReadOnly"; "("; ")"; ")"; ")"; ";"; "}"] =>
    match number start with
    | Some i => Some [emit [(n, PayloadSize); (owner, destination); (count, PayloadSize)]
                        (StepReturnReadOnlyView (mkAuthoredView true true i))]
    | None => None
    end
  | _ => None
  end.

Local Notation "'take' x 'from' e 'in' f" :=
  (match e with Some x => f | None => None end)
  (at level 10, x pattern, e at level 100, f at level 200).

Definition validator_body_ops program offsets ts :=
  take (frame, t1) from read_framing ts in
  take (locals, t2) from read_locals t1 in
  take (guards, t3) from read_limits t2 in
  take (sum, t4) from read_checksum program t3 in
  take (copy, t5) from read_copy offsets t4 in
  take view from read_return t5 in
  Some (frame ++ locals ++ guards ++ sum ++ copy ++ view)%list.

Record subprogram := functions {
  copy_ops : list operation;
  checksum_ops : list operation;
  entry_ops : list operation
}.

Definition closure (rows : list source_fragment) :=
  (* Theorem erasure removes twelve span laws before the call closure and
     seven scenarios after it. Both layouts use the same resolver. *)
  let functions_at :=
    match List.length rows with
    | 32 => firstn 3 (skipn 22 rows)
    | 13 => skipn 10 rows
    | _ => []
    end in
  (firstn 2 rows, functions_at).

Definition parse (rows : list source_fragment) : option subprogram :=
  match closure rows with
  | ([errors; packet], [copy; sum; entry]) =>
    take types from declaration_headers_after 0%N [errors; packet] in
    if list_eq_dec header_eq types (firstn 2 packet_interface) then
      take c from read_function copy
        (signature "private" "CopyPacketToDst" None UnitType copier []) copy_requirements [] in
      take s from read_function sum
        (signature "private" "ComputePacketChecksum" None ByteType checksum []) checksum_requirements [] in
      take v from read_function entry
        (signature "public" "PrepareAndValidatePacket" (Some "'dst") (PacketResult "'dst")
          caller [("writes", "dst"); ("reads", "pkt")]) entry_requirements validator_guarantees in
      take (copy_code, offsets) from copy_body_ops c in
      take (sum_code, program) from checksum_body_ops s in
      take validator from validator_body_ops program offsets v in
      Some (functions copy_code sum_code validator)
    else None
  | _ => None
  end.

Definition resolve rows :=
  take p from parse rows in
  if infer copier (copy_ops p) && infer checksum (checksum_ops p) && infer caller (entry_ops p)
  then Some (erase (entry_ops p)) else None.

Definition typed_erasure source rows steps :=
  PacketPackageSyntax.covers true 0%N source rows /\
  Forall2 (fun row decl => PacketPackageSyntax.matches row decl = true)
    rows PacketPackageSyntax.inventory /\
  exists p, parse rows = Some p /\
    well_typed copier (copy_ops p) /\ well_typed checksum (checksum_ops p) /\
    well_typed caller (entry_ops p) /\ erase (entry_ops p) = steps.

Theorem resolve_sound source rows steps :
  PacketPackageSyntax.check source rows = true -> resolve rows = Some steps ->
  typed_erasure source rows steps.
Proof.
  intros H. apply PacketPackageSyntax.check_sound in H. destruct H as [cover inventory].
  unfold resolve. destruct (parse rows) as [p|] eqn:E; [|discriminate].
  destruct (infer copier (copy_ops p) && infer checksum (checksum_ops p) && infer caller (entry_ops p))
    eqn:types; [|discriminate].
  repeat rewrite andb_true_iff in types. intros [= <-]. destruct types as [[C S] V].
  split; [exact cover|]. split; [exact inventory|]. exists p. repeat split; auto using infer_sound.
Qed.

(* Erasure preserves even the operations that emit no steps, including local
   bindings and borrow checks inside the two helpers. *)
Module P := PacketPackageSyntax.

Definition file_erasure source rows erased steps :=
  typed_erasure source rows steps /\
  erased = P.blank_theorems 0%N source rows /\
  P.covers true 0%N erased (P.retained rows) /\
  exists p, parse rows = Some p /\ parse (P.retained rows) = Some p /\
    well_typed copier (copy_ops p) /\ well_typed checksum (checksum_ops p) /\
    well_typed caller (entry_ops p) /\ erase (entry_ops p) = steps /\
    resolve (P.retained rows) = Some steps.

Theorem file_erasure_sound source rows erased steps :
  typed_erasure source rows steps ->
  resolve rows = Some steps ->
  P.check_blanks 0%N source erased rows = true ->
  P.covers true 0%N erased (P.retained rows) ->
  closure (P.retained rows) = closure rows ->
  file_erasure source rows erased steps.
Proof.
  intros typed resolved bytes covered selected. split; [exact typed |].
  assert (parsed : parse (P.retained rows) = parse rows) by (unfold parse; now rewrite selected).
  split; [now apply P.check_blanks_sound |]. split; [exact covered |].
  destruct typed as [_ [_ [p [original [copy [sum [entry same]]]]]]].
  exists p. rewrite parsed. repeat split; try assumption.
  unfold resolve. now rewrite parsed.
Qed.

(* The controls vary a receiver, a borrow, a width or a byte origin
   while keeping the surrounding production fixed. *)
Definition check_copy target source :=
  match copy_body_ops (PacketPackageSyntax.lex
    ("{ var a = dst.Slice(4, payloadLen); let b = pkt.Slice(4, payloadLen); " ++
     target ++ ".CopyPrefix(" ++ source ++ ", payloadLen); }")) with
  | Some (ops, _) => infer copier ops
  | None => false
  end.

Definition check_view mode owner count :=
  match read_return (PacketPackageSyntax.lex
    ("return Ok(ValidatedPacket(" ++ count ++ ", " ++ mode ++ " " ++ owner ++
     ".Slice(4, payloadLen).ReadOnly())); }")) with
  | Some ops => infer (("payloadLen", PayloadSize) :: ("rawLen", HeaderByte 1) :: caller) ops
  | None => false
  end.

Definition check_checksum_argument raw :=
  let env := ("payloadLen", PayloadSize) :: ("rawLen", HeaderByte 1) ::
             ("expectedChecksum", HeaderByte 2) :: caller in
  match read_checksum canonical_checksum (PacketPackageSyntax.lex
    ("let actualChecksum = ComputePacketChecksum(in pkt, " ++ raw ++ ", payloadLen);" ++
     "if (actualChecksum != expectedChecksum) { return Err(ChecksumRejected); }")) with
  | Some (ops, []) => infer env ops
  | _ => false
  end.

Theorem typing_controls :
  check_copy "a" "b" = true /\ check_copy "b" "a" = false /\
  check_view "in" "dst" "payloadLen" = true /\
  check_view "ref" "dst" "payloadLen" = false /\
  check_view "in" "pkt" "payloadLen" = false /\
  check_view "in" "dst" "rawLen" = false /\
  check_checksum_argument "rawLen" = true /\
  check_checksum_argument "expectedChecksum" = false /\
  check_checksum_argument "absent" = false /\
  infer caller [bind [("pkt", InputSpan)] "pkt" (HeaderByte 0)] = false /\
  infer caller [emit [("pkt", InputSpan)] (StepScrubWorkArea canonical_scrub)] = false.
Proof. vm_compute. repeat split. Qed.

End PacketTyping.
