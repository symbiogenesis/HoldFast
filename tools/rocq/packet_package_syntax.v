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
