(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import Strings.String Arith.PeanoNat Bool.Bool Lists.List ZArith.BinInt Lia.
Require Import FirstSlice packet_authored_core packet_package_syntax packet_source_correspondence.
Import ListNotations PacketAuthoredCore.GuardSyntax HoldFast_HoldFast_FirstSlice.

(* The four auxiliary declarations of the [packet file](../../examples/first_slice.hf)
   use fixed binders, signatures and control flow. Read their operands from the
   same [declaration rows](packet_package_syntax.v) before and after theorem
   erasure. Keep the write targets, byte origins and contract reads separate. *)
Module PacketAuxiliary.
Local Open Scope string_scope.
Local Open Scope nat_scope.

Local Notation "'take' x 'from' e 'in' f" :=
  (match e with Some x => f | None => None end)
  (at level 10, x pattern, e at level 100, f at level 200).

Inductive argument := B0 | B1 | B2 | B3 | B4 | B5 | B6 | B7.

Definition resolve (name : string) :=
  match name with
  | "b0" => Some B0 | "b1" => Some B1 | "b2" => Some B2 | "b3" => Some B3
  | "b4" => Some B4 | "b5" => Some B5 | "b6" => Some B6 | "b7" => Some B7
  | _ => None
  end.

Definition accesses := list (nat * argument).

Fixpoint read_accesses (ts : list string) : option accesses :=
  match ts with
  | [] => Some []
  | index :: name :: rest =>
    take i from PacketTyping.number index in
    take a from resolve name in
    take tail from read_accesses rest in
    Some ((i, a) :: tail)
  | _ => None
  end.

Definition operands (parts : list string) (row : source_fragment) :=
  let '(start, stop, bytes) := row in
  take ts from statement_tokens start stop bytes in
  if forallb (fun b => b <? 128) bytes then
    match PacketTyping.capture (flat_map PacketPackageSyntax.lex parts) ts with
    | Some (values, []) => Some values
    | _ => None
    end
  else None.

Definition read_make row :=
  match operands [
    "public definition Span<byte> MakePacket8(usize base,"; PacketPackageSyntax.packet_arguments;
    ") => let s0 = Span.AllocZeroed(base, ?) in";
    "let s1 = s0.Write(?, ?) in let s2 = s1.Write(?, ?) in";
    "let s3 = s2.Write(?, ?) in let s4 = s3.Write(?, ?) in";
    "let s5 = s4.Write(?, ?) in let s6 = s5.Write(?, ?) in";
    "let s7 = s6.Write(?, ?) in s7.Write(?, ?);"
  ] row with
  | Some (capacity :: writes) =>
    take n from PacketTyping.number capacity in
    take ops from read_accesses writes in
    Some (n, ops)
  | _ => None
  end.

Record writer := write_packet {
  minimum : nat;
  first_four : accesses;
  last_four : accesses;
  assignments : accesses
}.

Definition read_write row :=
  match operands [
    "public Unit WritePacket8(ref Span<byte> pkt,"; PacketPackageSyntax.packet_arguments;
    ") ~> writes(pkt) requires pkt.CanRead && pkt.CanWrite && pkt.Length >= ?";
    "ensures pkt[?] == ? && pkt[?] == ? && pkt[?] == ? && pkt[?] == ?";
    "ensures pkt[?] == ? && pkt[?] == ? && pkt[?] == ? && pkt[?] == ?";
    "{ pkt[?] = ?; pkt[?] = ?; pkt[?] = ?; pkt[?] = ?;";
    "  pkt[?] = ?; pkt[?] = ?; pkt[?] = ?; pkt[?] = ?; }"
  ] row with
  | Some (bound :: reads_and_writes) =>
    take n from PacketTyping.number bound in
    take ops from read_accesses reads_and_writes in
    Some (write_packet n (firstn 4 ops) (firstn 4 (skipn 4 ops)) (skipn 8 ops))
  | _ => None
  end.

Definition read_example row :=
  match operands [
    "public definition Span<byte> InhabitedByteSpan() => Span.AllocZeroed(0x1000, ?).Write(?, ?);"
  ] row with
  | Some [capacity; offset; value] =>
    take n from PacketTyping.number capacity in
    take i from PacketTyping.number offset in
    take b from PacketTyping.octet value in
    Some (n, i, b)
  | _ => None
  end.

Record header := prepare_header {
  required : nat;
  promised : nat;
  fill : nat;
  stores : list (nat * nat);
  offset : nat;
  count : nat
}.

Definition read_header row :=
  match operands [
    "public Span<byte> PrepareSliceHeader(ref Span<byte> dst) ~> writes(dst)";
    "requires dst.CanRead requires dst.CanWrite requires dst.Length >= ?";
    "ensures dst.Length == old(dst.Length) ensures result.Length == ? ensures !result.CanWrite";
    "{ foreach (let i in 0..dst.Length) invariant i <= dst.Length";
    "  invariant dst.CanRead && dst.CanWrite && dst.Base == old(dst.Base) && dst.Length == old(dst.Length)";
    "  decreases dst.Length - i { dst[i] = ?; } dst[?] = ?; dst[?] = ?;";
    "  let roView = dst.Slice(?, ?).ReadOnly(); return roView; }"
  ] row with
  | Some [bound; length; value; first; magic; second; flag; start; width] =>
    take n from PacketTyping.number bound in
    take k from PacketTyping.number length in
    take b from PacketTyping.octet value in
    take i from PacketTyping.number first in
    take x from PacketTyping.octet magic in
    take j from PacketTyping.number second in
    take y from PacketTyping.octet flag in
    take off from PacketTyping.number start in
    take len from PacketTyping.number width in
    Some (prepare_header n k b [(i, x); (j, y)] off len)
  | _ => None
  end.

Record program := definitions {
  constructor : nat * accesses;
  update : writer;
  example : nat * nat * nat;
  prepare : header
}.

Definition parse (rows : list source_fragment) :=
  take position from
    match List.length rows with 32 => Some 15 | 13 => Some 5 | _ => None end in
  match firstn 3 (skipn 2 rows), nth_error rows position with
  | [make; write; witness], Some init =>
    take m from read_make make in
    take w from read_write write in
    take e from read_example witness in
    take h from read_header init in
    Some (definitions m w e h)
  | _, _ => None
  end.

Definition canonical :=
  let lo := [(0, B0); (1, B1); (2, B2); (3, B3)] in
  let hi := [(4, B4); (5, B5); (6, B6); (7, B7)] in
  let all := (lo ++ hi)%list in
  definitions (8, all) (write_packet 8 lo hi all) (8, 0, 86)
    (prepare_header 8 4 0 [(0, 86); (3, 1)] 0 4).

Definition program_eq (a b : program) : {a = b} + {a <> b}.
Proof. repeat decide equality. Defined.

Definition check rows :=
  match parse rows with
  | Some p => if program_eq p canonical then true else false
  | None => false
  end.

Local Abbreviation byte := (holdfast_int 0).
Local Abbreviation span := (holdfast_Span byte).
Local Abbreviation size := holdfast_nat_to_usize.
Local Abbreviation len := (holdfast_Span_Length byte).
Local Abbreviation read := (holdfast_Span_Read byte).
Local Abbreviation can_read := (holdfast_Span_CanRead byte).
Local Abbreviation can_write := (holdfast_Span_CanWrite byte).
Local Abbreviation literal := PacketSourceCorrespondence.byte_literal.

Definition bind (b0 b1 b2 b3 b4 b5 b6 b7 : byte) (a : argument) :=
  match a with
  | B0 => b0 | B1 => b1 | B2 => b2 | B3 => b3
  | B4 => b4 | B5 => b5 | B6 => b6 | B7 => b7
  end.

Definition write_bytes (ops : accesses) (args : argument -> byte) (dst : span) :=
  fold_left (fun s op => holdfast_Span_Write byte s (size (fst op)) (args (snd op))) ops dst.

Definition make_packet (p : program) base args :=
  let '(n, writes) := constructor p in
  write_bytes writes args (holdfast_Span_AllocZeroed byte base (size n)).

Definition inhabited_span (p : program) :=
  let '(n, i, v) := example p in
  holdfast_Span_Write byte (holdfast_Span_AllocZeroed byte (size 4096) (size n)) (size i) (literal v).

(* Use the [symbolic fill rule](../../docs/tooling/elaboration-prototype.md#values-and-control-flow)
   for the zero-based, full-length loop. Compare it below with the individual
   indexed writes, whose store representation can differ. *)
Definition clear (h : header) (dst : span) :=
  holdfast_Span_Fill byte dst (size 0) (len dst) (literal (fill h)).

Definition write_header (ops : list (nat * nat)) (dst : span) :=
  fold_left (fun s op => holdfast_Span_Write byte s (size (fst op)) (literal (snd op))) ops dst.

Definition finish_header (h : header) (cleared : span) :=
  let post := write_header (stores h) cleared in
  (holdfast_Span_ReadOnly byte (holdfast_Span_Slice byte post (size (offset h)) (size (count h))), post).

Definition prepare_slice (h : header) (dst : span) := finish_header h (clear h dst).

Definition write_range (val : byte) (dst : span) (indices : list (holdfast_int 4)) :=
  fold_left (fun s i => holdfast_Span_Write byte s i val) indices dst.

Definition invariant (before after : span) :=
  len after = len before /\
  holdfast_Span_Base byte after = holdfast_Span_Base byte before /\
  can_read after = can_read before /\ can_write after = can_write before.

Lemma iterate_read val dst indices i :
  read (write_range val dst indices) i =
    if existsb (holdfast_int_eq 4 i) indices then val else read dst i.
Proof.
  unfold write_range. revert dst. induction indices as [|j tail IH]; intro dst; [reflexivity |].
  cbn [fold_left existsb]. rewrite IH.
  cbn [holdfast_Span_Read holdfast_Span_Write holdfast_Span_Store holdfast_store_lookup].
  destruct (holdfast_int_eq 4 i j), (existsb (holdfast_int_eq 4 i) tail); reflexivity.
Qed.

(* Both [annotated loops](../../examples/first_slice.hf) start at zero.
   Derive their index sequence from the bound and the checked increment.
   Every step preserves every byte beyond the bound, including a caller's
   frame index. The induction is symbolic even for the billion-byte case. *)
Module Loop.
Local Open Scope Z_scope.
Module W := HoldFastWordReplay.
Local Abbreviation rank := (W.unsigned 4).
Local Abbreviation less := (holdfast_int_lt 4).
Local Abbreviation le := (holdfast_int_le 4).
Local Abbreviation remaining := (holdfast_int_sub 4).
Definition advance i := holdfast_int_add 4 i (size 1).

Lemma decrease bound i :
  rank i <= rank bound -> rank (remaining bound i) = rank bound - rank i.
Proof.
  intro bound_ok. pose proof (W.sum_cases 4 i (remaining bound i)) as cases.
  cbv zeta in cases. rewrite holdfast_int_sub_add in cases.
  pose proof (W.range 4 (remaining bound i)) as limit. rewrite W.full_capacity in limit.
  lia.
Qed.

Lemma successor i bound :
  rank i < rank bound ->
  holdfast_int_chk_add 4 i (size 1) = holdfast_Result_Ok _ _ (advance i) /\
  rank (advance i) = rank i + 1.
Proof.
  intro active. pose proof (W.range 4 bound).
  assert (one : rank (size 1) = 1) by reflexivity.
  split; [apply W.add_ok; [reflexivity | lia] |].
  unfold advance. rewrite W.sum by lia. lia.
Qed.

Fixpoint visits i fuel :=
  match fuel with O => [] | S n => i :: visits (advance i) n end.

Definition indices bound := visits (size 0) (Z.to_nat (rank bound)).

Definition annotations before bound i current :=
  le i bound = true /\ invariant before current /\
  can_read current = true /\ can_write current = true /\
  (forall j, le bound j = true -> read current j = read before j) /\
  holdfast_int_chk_sub 4 bound i = holdfast_Result_Ok _ _ (remaining bound i).

Fixpoint trace before bound val i current steps : Prop :=
  annotations before bound i current /\
  match steps with
  | [] => i = bound
  | j :: rest =>
      j = i /\ less i bound = true /\ less i (len current) = true /\
      holdfast_int_chk_add 4 i (size 1) = holdfast_Result_Ok _ _ (advance i) /\
      less (remaining bound (advance i)) (remaining bound i) = true /\
      trace before bound val (advance i) (holdfast_Span_Write byte current j val) rest
  end.

Lemma walk before bound val fuel i current :
  le bound (len before) = true ->
  rank i + Z.of_nat fuel = rank bound ->
  annotations before bound i current ->
  trace before bound val i current (visits i fuel) /\
  forall j, In j (visits i fuel) <-> rank i <= rank j < rank bound.
Proof.
  intros fits. revert i current.
  induction fuel as [|fuel IH]; intros i current count inv.
  - split.
    + split; [exact inv |]. apply holdfast_int_le_antisym; apply W.le; [reflexivity | lia | reflexivity | lia].
    + intro j. cbn [visits In]. lia.
  - destruct (successor i bound ltac:(lia)) as [increment next].
    pose proof inv as [_ [meta [rd [wr [frame _]]]]].
    assert (active : less i bound = true) by (apply W.lt; [reflexivity | lia]).
    assert (step : annotations before bound (advance i) (holdfast_Span_Write byte current i val)).
    { split; [apply W.le; [reflexivity | lia] |].
      split; [exact meta |]. split; [exact rd |]. split; [exact wr |]. split.
      - intros j past. rewrite holdfast_Span_Read_write_other_ne; [now apply frame |].
        unfold holdfast_int_ne. destruct (holdfast_int_eq 4 i j) eqn:eq; [|reflexivity].
        apply holdfast_int_eq_true in eq. subst j.
        exact (holdfast_int_lt_le_contra _ 4 _ _ active past).
      - apply W.sub_ok; [reflexivity | lia]. }
    destruct (IH (advance i) _ ltac:(lia) step) as [tail members].
    split.
    + split; [exact inv |].
      split; [reflexivity |]. split; [exact active |]. split.
      * rewrite (proj1 meta). exact (holdfast_int_lt_le_trans 4 _ _ _ active fits).
      * split; [exact increment |]. split; [|exact tail].
        apply W.lt; [reflexivity |]. rewrite !decrease by lia. lia.
    + intro j. cbn [visits In]. rewrite members. split.
      * intros [-> | in_tail]; lia.
      * intro inside. destruct (Z.eq_dec (rank i) (rank j)) as [same | diff]; [left | right; lia].
        apply holdfast_int_le_antisym; apply W.le; [reflexivity | lia | reflexivity | lia].
Qed.

Theorem loop_annotations dst bound val :
  can_read dst = true -> can_write dst = true -> le bound (len dst) = true ->
  trace dst bound val (size 0) dst (indices bound) /\
  invariant dst (write_range val dst (indices bound)) /\
  forall i, read (write_range val dst (indices bound)) i =
            read (holdfast_Span_Fill byte dst (size 0) bound val) i.
Proof.
  intros rd wr fits. pose proof (W.range 4 bound).
  assert (zero : rank (size 0) = 0) by reflexivity.
  assert (initial : annotations dst bound (size 0) dst).
  { split; [apply W.le; [reflexivity | lia] |]. split; [repeat split |].
    split; [exact rd |]. split; [exact wr |]. split; [intros; reflexivity |].
    apply W.sub_ok; [reflexivity | lia]. }
  destruct (walk dst bound val (Z.to_nat (rank bound)) (size 0) dst fits ltac:(lia) initial) as [run visits_all].
  split; [exact run |]. split.
  { clear run visits_all initial rd wr fits. generalize (indices bound). intro steps.
    revert dst. induction steps as [|i tail IH]; intro dst; [repeat split |].
    exact (IH (holdfast_Span_Write byte dst i val)). }
  intro i. rewrite iterate_read.
  assert (membership : In i (indices bound) <-> holdfast_in_extent i (size 0) bound = true).
  { unfold indices. rewrite visits_all.
    change (rank (size 0) <= rank i < rank bound <-> (le (size 0) i && less i bound)%bool = true).
    now rewrite andb_true_iff, (W.le 4 _ _ eq_refl), (W.lt 4 _ _ eq_refl). }
  assert (test : existsb (holdfast_int_eq 4 i) (indices bound) = holdfast_in_extent i (size 0) bound).
  { apply Bool.eq_true_iff_eq. rewrite existsb_exists, <- membership. split.
    - intros [j [present eq]]. now rewrite (holdfast_int_eq_true 4 i j eq).
    - intro present. exists i. split; [exact present | apply holdfast_int_eq_refl]. }
  rewrite test. reflexivity.
Qed.

Theorem loop_controls :
  let d := holdfast_Span_AllocZeroed byte (size 0) (size 3) in
  let check := trace d (size 2) (literal 1) (size 0) d in
  check [size 0; size 1] /\
  ~ check [size 0; size 0] /\
  ~ check [size 0] /\
  ~ check [size 0; size 1; size 2] /\
  ~ annotations d (size 2) (size 1) (holdfast_Span_Write byte d (size 2) (literal 1)).
Proof.
  intros d check. unfold check. split.
  - exact (proj1 (loop_annotations d (size 2) (literal 1) eq_refl eq_refl eq_refl)).
  - repeat split.
    1-3: intros [_ [_ [_ [_ [_ [_ [_ bad]]]]]]].
    + destruct bad as [duplicate _]. vm_compute in duplicate. discriminate duplicate.
    + vm_compute in bad. discriminate bad.
    + destruct bad as [_ [_ [_ [_ [_ [_ [_ [overrun _]]]]]]]].
      vm_compute in overrun. discriminate overrun.
    + intros [_ [_ [_ [_ [frame _]]]]]. specialize (frame (size 2) eq_refl).
      vm_compute in frame. discriminate frame.
Qed.
End Loop.

Definition loop_law (h : header) :=
  forall dst, can_read dst = true -> can_write dst = true ->
    let steps := Loop.indices (len dst) in
    let after := write_range (literal (fill h)) dst steps in
    Loop.trace dst (len dst) (literal (fill h)) (size 0) dst steps /\
    invariant dst after /\ forall i, read after i = read (clear h dst) i.

Lemma loop_law_sound h : loop_law h.
Proof.
  intros dst rd wr. apply Loop.loop_annotations; [exact rd | exact wr | apply holdfast_int_le_refl].
Qed.

(* Compare the loop's indexed writes with the symbolic fill all the way
   through the two header stores and the returned read-only slice. *)
Local Abbreviation metadata := PacketSourceCorrespondence.descriptor_metadata.
Definition agrees (x y : span) := metadata x = metadata y /\ forall i, read x i = read y i.

Lemma header_writes_agree ops x y :
  agrees x y -> agrees (write_header ops x) (write_header ops y).
Proof.
  unfold write_header. revert x y. induction ops as [|[idx val] tail IH]; intros x y same.
  - exact same.
  - cbn [fold_left]. apply IH. destruct same as [meta bytes]. split; [exact meta |].
    intro i. change ((if holdfast_int_eq 4 i (size idx) then literal val else read x i) =
                     (if holdfast_int_eq 4 i (size idx) then literal val else read y i)).
    now rewrite bytes.
Qed.

Definition header_agrees (h : header) (view post : span -> span) :=
  forall dst, can_read dst = true -> can_write dst = true ->
    holdfast_int_ge 4 (len dst) (size (required h)) = true ->
    let steps := Loop.indices (len dst) in
    let cleared := write_range (literal (fill h)) dst steps in
    let '(v, d) := finish_header h cleared in
    Loop.trace dst (len dst) (literal (fill h)) (size 0) dst steps /\
    agrees d (post dst) /\ agrees v (view dst).

Theorem header_execution h view post :
  loop_law h ->
  (forall dst, prepare_slice h dst = (view dst, post dst)) ->
  header_agrees h view post.
Proof.
  intros law exports dst rd wr _ steps cleared.
  destruct (law dst rd wr) as [trace [_ bytes]].
  assert (same : agrees cleared (clear h dst)).
  { split; [|exact bytes]. unfold cleared, steps. generalize (Loop.indices (len dst)).
    intro indices. change (metadata (write_range (literal (fill h)) dst indices) = metadata dst).
    clear trace bytes rd wr steps cleared. revert dst. induction indices as [|i tail IH]; intro dst.
    - reflexivity.
    - exact (IH (holdfast_Span_Write byte dst i (literal (fill h)))). }
  pose proof (header_writes_agree (stores h) _ _ same) as writes.
  specialize (exports dst). unfold prepare_slice, finish_header in exports.
  injection exports as <- <-. split; [exact trace |]. split; [exact writes |].
  destruct writes as [meta values]. split.
  - unfold metadata in *. cbn [holdfast_Span_ReadOnly holdfast_Span_Slice holdfast_Span_Base
      holdfast_Span_Length holdfast_Span_Tag holdfast_Span_PermRead holdfast_Span_PermWrite].
    injection meta as base _ tag read_perm _. now rewrite base, tag, read_perm.
  - intro i. exact (values (holdfast_int_add 4 (size (offset h)) i)).
Qed.

(* Omitting the last clear leaves the four returned bytes and descriptor
   unchanged. A caller inspecting its destination can still tell. *)
Theorem header_control :
  let h := prepare canonical in
  let dst := holdfast_Span_Write byte (holdfast_Span_AllocZeroed byte (size 0) (size 8))
    (size 7) (literal 1) in
  let short := finish_header h (write_range (literal 0) dst (Loop.indices (size 7))) in
  let complete := prepare_slice h dst in
  metadata (fst short) = metadata (fst complete) /\
  Forall (fun i => read (fst short) (size i) = read (fst complete) (size i)) [0; 1; 2; 3] /\
  ~ agrees (snd short) (snd complete).
Proof.
  intros h dst short complete. split; [reflexivity |]. split; [repeat constructor |].
  intros [_ bytes]. specialize (bytes (size 7)). vm_compute in bytes. discriminate.
Qed.

Definition same_exports (p : program) :=
  (forall base pkt b0 b1 b2 b3 b4 b5 b6 b7,
    let args := bind b0 b1 b2 b3 b4 b5 b6 b7 in
    make_packet p base args = holdfast_d9_MakePacket8 base b0 b1 b2 b3 b4 b5 b6 b7 /\
    (tt, write_bytes (assignments (update p)) args pkt) =
      (holdfast_d10_WritePacket8 pkt b0 b1 b2 b3 b4 b5 b6 b7,
       holdfast_d10_WritePacket8_post_pkt pkt b0 b1 b2 b3 b4 b5 b6 b7)) /\
  inhabited_span p = holdfast_d19_InhabitedByteSpan tt /\
  (forall dst, prepare_slice (prepare p) dst =
    (holdfast_d30_PrepareSliceHeader dst, holdfast_d30_PrepareSliceHeader_post_dst dst)).

Definition reads_match (ops : accesses) (args : argument -> byte) (post : span) :=
  fold_left (fun ok op => holdfast_and ok
    (holdfast_int_eq 0 (read post (size (fst op))) (args (snd op)))) ops true.

Definition contracts (p : program) :=
  (forall pkt b0 b1 b2 b3 b4 b5 b6 b7,
    let args := bind b0 b1 b2 b3 b4 b5 b6 b7 in
    let w := update p in
    let post := write_bytes (assignments w) args pkt in
    holdfast_and (holdfast_and (can_read pkt) (can_write pkt))
      (holdfast_int_ge 4 (len pkt) (size (minimum w))) = true ->
    reads_match (first_four w) args post = true /\ reads_match (last_four w) args post = true) /\
  (forall dst,
    let h := prepare p in
    let '(view, post) := prepare_slice h dst in
    can_read dst = true -> can_write dst = true ->
    holdfast_int_ge 4 (len dst) (size (required h)) = true ->
    len post = len dst /\ len view = size (promised h) /\ holdfast_not (can_write view) = true).

Definition in_bounds (p : program) :=
  let '(capacity, writes) := constructor p in
  let '(n, i, _) := example p in
  let w := update p in
  let h := prepare p in
  Forall (fun op => fst op < capacity) writes /\
  Forall (fun op => fst op < minimum w)
    (first_four w ++ last_four w ++ assignments w)%list /\
  i < n /\
  Forall (fun op => fst op < required h) (stores h) /\
  offset h + count h <= required h.

Definition correspondence rows :=
  exists p, parse rows = Some p /\ in_bounds p /\ loop_law (prepare p) /\ same_exports p /\ contracts p.

Theorem check_sound rows : check rows = true -> correspondence rows.
Proof.
  unfold check. destruct (parse rows) as [p|] eqn:parsed; [|discriminate].
  destruct (program_eq p canonical) as [->|]; [|discriminate].
  intros _. exists canonical. split; [exact parsed |].
  split; [unfold in_bounds; repeat constructor |].
  split; [apply loop_law_sound |].
  split; [unfold same_exports; repeat split; reflexivity |].
  split.
  - intros pkt b0 b1 b2 b3 b4 b5 b6 b7 args w post pre. split.
    + exact (holdfast_d10_WritePacket8_ensures_0 pkt b0 b1 b2 b3 b4 b5 b6 b7 pre).
    + exact (holdfast_d10_WritePacket8_ensures_1 pkt b0 b1 b2 b3 b4 b5 b6 b7 pre).
  - intros dst h rd wr ge. split.
    + exact (holdfast_d30_PrepareSliceHeader_ensures_0 dst rd wr ge).
    + split.
      * exact (holdfast_d30_PrepareSliceHeader_ensures_1 dst rd wr ge).
      * exact (holdfast_d30_PrepareSliceHeader_ensures_2 dst rd wr ge).
Qed.

(* Substituting b6 at the last write leaves all offsets in bounds. A caller
   that passes distinct final bytes can still observe the difference. *)
Definition changed_last_argument :=
  let '(n, ops) := constructor canonical in
  definitions (n, (firstn 7 ops ++ [(7, B6)])%list)
    (update canonical) (example canonical) (prepare canonical).

Theorem auxiliary_controls rows :
  parse rows = Some changed_last_argument ->
  check rows = false /\ in_bounds changed_last_argument /\
  forall base b0 b1 b2 b3 b4 b5 b6 b7,
    b6 <> b7 ->
    let args := bind b0 b1 b2 b3 b4 b5 b6 b7 in
    read (make_packet changed_last_argument base args) (size 7) <>
    read (holdfast_d9_MakePacket8 base b0 b1 b2 b3 b4 b5 b6 b7) (size 7).
Proof.
  intros parsed. split; [unfold check; rewrite parsed; reflexivity |].
  split; [unfold in_bounds; repeat constructor |].
  intros base b0 b1 b2 b3 b4 b5 b6 b7 distinct args. exact distinct.
Qed.

End PacketAuxiliary.
