# SPDX-License-Identifier: Apache-2.0
"""Check the [packet](../../examples/first_slice.hf) word equations in the external Clight semantics."""

import os
import re
import subprocess
import tempfile
from pathlib import Path
from typing import Final, cast

from toolchain import (
    compiler_diff,
    corpus,
    env,
    first_slice,
    packet_bundle,
    packet_clight_dump,
    packet_clight_sites,
    packet_source_core,
    parser,
    proofenv,
    rocq_cache,
    solver_ledger,
)
from toolchain.hashing import file_sha256, read_bounded, sha256_bytes
from toolchain.jsonutil import json_digest

type Record = dict[str, object]

# Only the Q39 development build reviewed for this proof. Compile from the
# sealed source subset, never from the supplied Makefile or object files.
_CCOMP: Final = "72f7895dafb721732fbc31c8cd48fd0ac9d900dadc4f704405a5bd5d133cce7a"
_CLOSURE: Final = "751eb671b43997e5cf1153105d8ed77dcb95156ff408b5ead659016184a62105"
_DUMP_LIMIT: Final = 1024 * 1024
_UNITS: Final = {
    "lib": "Axioms Coqlib Floats IEEE754_extra Integers Intv Maps Zbits",
    "common": "AST Builtins Builtins0 Errors Events Globalenvs Linking Memdata Memory Memtype Smallstep Values",
    "riscV": "Archi Builtins1",
    "security": "Split",
    "cfrontend": "Clight Cop Ctypes",
    "flocq/Calc": "Bracket Div Operations Round Sqrt",
    "flocq/Core": "Core Defs Digits FIX FLT FLX Float_prop Generic_fmt Raux Round_NE Round_pred Ulp Zaux",
    "flocq/IEEE754": "Binary BinarySingleNaN Bits",
    "flocq/Prop": "Relative Round_odd Sterbenz",
}
_ROOTS: Final = [
    "-R", "lib", "compcert.lib", "-R", "common", "compcert.common", "-R", "riscV", "compcert.riscV",
    "-R", "cfrontend", "compcert.cfrontend", "-R", "security", "compcert.security", "-R", "flocq", "Flocq",
]
_THEOREMS: Final = ("length_additions", "checksum_addition", "length_guards", "checksum_guards", "checksum_read")
_TEMP: Final = r"\$__vos_typed_[0-9]+_[0-9]+_result"
_EXPRESSIONS: Final = (
    {"bound": rf"({_TEMP}) < 4LLU", "selected": rf"({_TEMP}) < ({_TEMP})",
     "pointers": rf"({_TEMP}), ({_TEMP})", "read_offset": rf"\(long long\) \(({_TEMP}) \+ ({_TEMP})\) \* 1LL"},
    {"widen": rf"\(unsigned long long\) ({_TEMP})", "limit": rf"({_TEMP}) > 4LLU",
     "packet_test": rf"({_TEMP}) > ({_TEMP})"},
    {"destination_test": rf"({_TEMP}) > ({_TEMP})"},
)
_USED: Final = (
    "Stdlib.Logic.Classical_Prop.classic",
    "Stdlib.Logic.FunctionalExtensionality.functional_extensionality_dep",
    "Stdlib.Reals.ClassicalDedekindReals.sig_forall_dec",
    "Stdlib.Reals.ClassicalDedekindReals.sig_not_dec",
    "compcert.riscV.Archi.ptr64",
)
_LOADED: Final = (
    *_USED,
    "Stdlib.Logic.Eqdep.Eq_rect_eq.eq_rect_eq",
    "Stdlib.Logic.ProofIrrelevance.proof_irrelevance",
    "compcert.common.AST.COMP.comp_eqb_neq",
    "compcert.common.AST.COMP.comp_eqb_refl",
    "compcert.common.AST.COMP.comp_to_pos_inj",
    "compcert.common.Events.external_functions_properties",
    "compcert.common.Events.external_functions_sem",
    "compcert.common.Events.inline_assembly_properties",
    "compcert.common.Events.inline_assembly_sem",
    "compcert.lib.Axioms.proof_irr",
)

_PROOF = r"""(* SPDX-License-Identifier: Apache-2.0 *)

From Stdlib Require Import NArith ZArith Lia Lists.List Strings.String Bool.Bool.
Require Import packet_authored_core packet_source_correspondence PacketAuthoredBinding.
From compcert.lib Require Import Maps Integers.
From compcert.common Require Import Memory Values.
From compcert.cfrontend Require Import Ctypes Cop Clight.
Import ListNotations PacketAuthoredCore PacketAuthoredBinding.PacketAuthoredBinding FirstSlice.HoldFast_HoldFast_FirstSlice.
Local Open Scope string_scope.
Local Open Scope nat_scope.

Definition ulong := Tlong Unsigned noattr.
Definition word (n : nat) := Int64.repr (Z.of_nat n).

(* The typed source record supplies the identifiers in declaration order.
   Check every operand against its printed register name and declaration. *)
Definition operand := (string * positive)%type.
Definition declarations : list (positive * (string * string)) :=
  [{declarations}].
Definition recorded (t : operand) (ty : string) :=
  List.find (fun row => Pos.eqb (fst row) (snd t)) declarations =
    Some (snd t, (fst t, ty)).

Definition printed_add (expression : string) (temp : operand) :=
  if String.eqb expression (String.append "4LLU + " (fst temp)) then
    Some (Ebinop Oadd (Econst_long (word 4) ulong) (Etempvar (snd temp) ulong) ulong)
  else None.

Definition agrees (expression : string) (temp : operand) (rhs : holdfast_int 4) (n : nat) :=
  holdfast_int_chk_add 4 (holdfast_nat_to_usize 4) rhs =
    holdfast_Result_Ok (holdfast_int 4) holdfast_ArithmeticError (holdfast_nat_to_usize (4 + n)) /\
  Int64.unsigned (word (4 + n)) = Z.of_nat (4 + n) /\
  recorded temp "unsigned long long" /\
  forall ge e cp le m,
    PTree.get (snd temp) le = Some (Vlong (word n)) ->
    exists a, printed_add expression temp = Some a /\
      eval_expr ge e cp le m a (Vlong (word (4 + n))).

Lemma eval_add expression temp rhs n :
  expression = String.append "4LLU + " (fst temp) -> recorded temp "unsigned long long" ->
  n <= 4 -> PacketWords.fits 4 n ->
  rhs = holdfast_nat_to_usize n -> checked_offset 4 rhs ->
  agrees expression temp rhs n.
Proof.
  intros -> declared bound fits -> guard. unfold PacketWords.fits in fits.
  assert (range : (0 <= Z.of_nat (4 + n) <= Int64.max_unsigned)%Z).
  { change (0 <= Z.of_nat (4 + n) <= 18446744073709551615)%Z. lia. }
  split.
  - unfold checked_offset in guard. rewrite guard.
    destruct n as [|[|[|[|[|n]]]]]; try reflexivity; lia.
  - split; [apply Int64.unsigned_repr; exact range |].
    split; [exact declared |]. intros ge e cp le m lookup.
    unfold printed_add. rewrite String.eqb_refl. eexists. split; [reflexivity |].
    eapply eval_Ebinop; [apply eval_Econst_long | apply eval_Etempvar; exact lookup |].
    assert (add : Int64.add (word 4) (word n) = word (4 + n)).
    { unfold word. rewrite Int64.add_unsigned, !Int64.unsigned_repr, Nat2Z.inj_add; [reflexivity | lia | lia]. }
    cbn. unfold sem_binarith, sem_cast. cbn.
    destruct Archi.ptr64; exact (f_equal (fun x => Some (Vlong x)) add).
Qed.

Definition widened n := holdfast_int_from 0 4 (PacketSourceCorrespondence.byte_literal n).

Theorem length_additions inp :
  (length_payload_limit extracted_length <? pi_raw_len inp) = false ->
  agrees "{packet_expr}" {packet_temp} (widened (pi_raw_len inp)) (pi_raw_len inp) /\
  agrees "{destination_expr}" {destination_temp} (widened (pi_raw_len inp)) (pi_raw_len inp).
Proof.
  intro allowed.
  destruct (proj1 (binding_guard_nonoverflow inp) allowed) as [pkt dst].
  destruct (proj2 binding_guard_word_equations) as [pkt_word dst_word].
  apply Nat.ltb_ge in allowed. change (pi_raw_len inp <= 4) in allowed.
  assert (repr : widened (pi_raw_len inp) = holdfast_nat_to_usize (pi_raw_len inp)).
  { destruct (pi_raw_len inp) as [|[|[|[|[|n]]]]]; try reflexivity; lia. }
  split.
  - apply eval_add; [reflexivity | reflexivity | exact allowed | exact pkt | exact repr | apply pkt_word].
  - apply eval_add; [reflexivity | reflexivity | exact allowed | exact dst | exact repr | apply dst_word].
Qed.

Theorem checksum_addition inp i :
  evaluate_length extracted_length inp = true ->
  (i <? pi_raw_len inp) = true ->
  agrees "{index_expr}" {index_temp} (holdfast_nat_to_usize i) i /\
  4 + i < pi_pkt_len inp.
Proof.
  intros valid selected.
  destruct (proj2 (binding_guard_nonoverflow inp) i valid selected) as [fits inside].
  apply authored_length_guards_payload_extents in valid as [limit _].
  change (pi_raw_len inp <= 4) in limit. apply Nat.ltb_lt in selected.
  split; [| exact inside].
  apply eval_add; [reflexivity | reflexivity | lia | exact fits | reflexivity |].
  pose proof (proj1 binding_guard_word_equations) as words.
  rewrite Forall_forall in words. apply words. apply in_seq.
  change (0 <= i < 0 + (4 - 0)). lia.
Qed.

Definition represented n := (0 <= Z.of_nat n <= Int64.max_unsigned)%Z.

Lemma small_word n : n <= 255 -> represented n.
Proof.
  unfold represented. change (n <= 255 -> (0 <= Z.of_nat n <= 18446744073709551615)%Z). lia.
Qed.

Lemma unsigned_lt x y :
  represented x -> represented y -> Int64.ltu (word x) (word y) = (x <? y).
Proof.
  intros left right. unfold Int64.ltu, word.
  rewrite (Int64.unsigned_repr _ left), (Int64.unsigned_repr _ right).
  destruct (Coqlib.zlt (Z.of_nat x) (Z.of_nat y)); symmetry.
  - apply Nat.ltb_lt. lia.
  - apply Nat.ltb_ge. lia.
Qed.

Definition widens (text : string) (source : operand) (n : nat) :=
  text = String.append "(unsigned long long) " (fst source) /\
  recorded source "unsigned char" /\
  forall ge e cp le m,
    PTree.get (snd source) le = Some (Vint (Int.repr (Z.of_nat n))) ->
    eval_expr ge e cp le m (Ecast (Etempvar (snd source) (Tint I8 Unsigned noattr)) ulong)
      (Vlong (word n)).

Lemma eval_widen text source n :
  text = String.append "(unsigned long long) " (fst source) -> recorded source "unsigned char" ->
  n <= 255 -> widens text source n.
Proof.
  intros spelling declared byte. split; [exact spelling |]. split; [exact declared |].
  intros ge e cp le m raw. eapply eval_Ecast; [apply eval_Etempvar; exact raw |].
  change (Some (Vlong (Int64.repr (Int.unsigned (Int.repr (Z.of_nat n))))) = Some (Vlong (word n))).
  rewrite Int.unsigned_repr; [reflexivity |]. change (0 <= Z.of_nat n <= 4294967295)%Z. lia.
Qed.

(* A missing right temporary denotes the literal 4LLU. *)
Definition spelling (left : operand) (right : option operand) (less : bool) :=
  String.append (fst left) (String.append (if less then " < " else " > ")
    (match right with Some t => fst t | None => "4LLU" end)).

Definition comparison_operands left right :=
  recorded left "unsigned long long" /\
  match right with Some t => recorded t "unsigned long long" | None => True end.

Definition compares (text : string) (left : operand) (right : option operand) (less : bool)
    (x y : nat) (result : bool) :=
  text = spelling left right less /\
  comparison_operands left right /\
  forall ge e cp le m,
    PTree.get (snd left) le = Some (Vlong (word x)) ->
    (match right with
     | Some t => PTree.get (snd t) le = Some (Vlong (word y))
     | None => True end) ->
    eval_expr ge e cp le m
      (Ebinop (if less then Olt else Ogt) (Etempvar (snd left) ulong)
        (match right with Some t => Etempvar (snd t) ulong
                        | None => Econst_long (word 4) ulong end) type_int32s)
      (Val.of_bool result).

Lemma eval_comparison text left right less x y :
  text = spelling left right less -> comparison_operands left right -> (right = None -> y = 4) ->
  represented x -> represented y ->
  compares text left right less x y (if less then x <? y else y <? x).
Proof.
  intros printed declared literal rx ry. split; [exact printed |]. split; [exact declared |].
  intros ge e cp le m lhs rhs.
  eapply eval_Ebinop with (v1 := Vlong (word x)) (v2 := Vlong (word y)).
  - now apply eval_Etempvar.
  - destruct right; [now apply eval_Etempvar |]. rewrite (literal eq_refl). apply eval_Econst_long.
  - rewrite <- (unsigned_lt _ _ rx ry), <- (unsigned_lt _ _ ry rx).
    destruct right, less; cbn; unfold sem_binarith, sem_cast; cbn; destruct Archi.ptr64; reflexivity.
Qed.

Theorem length_guards inp :
  pi_raw_len inp <= 255 -> represented (pi_pkt_len inp) -> represented (pi_dst_len inp) ->
  let n := pi_raw_len inp in
  exists over short truncated,
    widens "{widen_expr}" {widen_1} n /\
    compares "{limit_expr}" {limit_1} None false n 4 over /\
    (over = false ->
      agrees "{packet_expr}" {packet_temp} (widened n) n /\
      compares "{packet_test_expr}" {packet_test_1} (Some {packet_test_2}) false
        (4 + n) (pi_pkt_len inp) short) /\
    (over = false -> short = false ->
      agrees "{destination_expr}" {destination_temp} (widened n) n /\
      compares "{destination_test_expr}" {destination_test_1} (Some {destination_test_2}) false
        (4 + n) (pi_dst_len inp) truncated) /\
    negb ((over || short) || truncated) = evaluate_length extracted_length inp.
Proof.
  intros byte pkt dst n.
  exists (4 <? n), (pi_pkt_len inp <? 4 + n), (pi_dst_len inp <? 4 + n).
  split; [apply eval_widen; [reflexivity | reflexivity | exact byte] |].
  split; [apply eval_comparison; [reflexivity | split; [reflexivity | exact I] | reflexivity
    | now apply small_word | apply small_word; lia] |].
  split.
  - intro allowed. split; [exact (proj1 (length_additions inp allowed)) |].
    apply Nat.ltb_ge in allowed.
    apply eval_comparison; [reflexivity | split; reflexivity | discriminate | apply small_word; lia | exact pkt].
  - split; [| reflexivity]. intros allowed _. split; [exact (proj2 (length_additions inp allowed)) |].
    apply Nat.ltb_ge in allowed.
    apply eval_comparison; [reflexivity | split; reflexivity | discriminate | apply small_word; lia | exact dst].
Qed.

Theorem checksum_guards inp i :
  evaluate_length extracted_length inp = true -> represented i ->
  exists active selected,
    compares "{bound_expr}" {bound_1} None true i 4 active /\
    (active = true ->
      compares "{selected_expr}" {selected_1} (Some {selected_2}) true
        i (pi_raw_len inp) selected) /\
    (active && selected) = (i <? pi_raw_len inp) /\
    (active && selected = true ->
      agrees "{index_expr}" {index_temp} (holdfast_nat_to_usize i) i /\
      4 + i < pi_pkt_len inp).
Proof.
  intros valid ri. pose proof (proj1 (authored_length_guards_payload_extents inp valid)) as limit.
  change (pi_raw_len inp <= 4) in limit.
  exists (i <? 4), (i <? pi_raw_len inp).
  split; [apply eval_comparison; [reflexivity | split; [reflexivity | exact I] | reflexivity
    | exact ri | apply small_word; lia] |].
  split; [intro active; apply eval_comparison; [reflexivity | split; reflexivity | discriminate
    | exact ri | apply small_word; lia] |].
  split.
  - destruct (i <? 4) eqn:active; [reflexivity |].
    apply Nat.ltb_ge in active. symmetry. apply Nat.ltb_ge. lia.
  - rewrite andb_true_iff. intros [_ selected]. exact (checksum_addition inp i valid selected).
Qed.

Definition byte_pointer := Tpointer (Tint I8 Unsigned noattr) noattr.
Definition span_pointer id := Tpointer (Tstruct id noattr) noattr.
Definition slong := Tlong Signed noattr.

Definition read_arguments (text : string) (backing packet index : operand) i :=
  text = String.append (fst backing) (String.append ", " (fst packet)) /\
  recorded backing "unsigned char *" /\ recorded packet "struct holdfast_span_byte *" /\
  recorded index "unsigned long long" /\
  forall ge e cp le m span_id b ofs s pos,
    PTree.get (snd backing) le = Some (Vptr b ofs) ->
    PTree.get (snd packet) le = Some (Vptr s pos) ->
    PTree.get (snd index) le = Some (Vlong (word i)) ->
    exists a, printed_add "{index_expr}" index = Some a /\
      eval_exprlist ge e cp le m
        [Etempvar (snd backing) byte_pointer; Etempvar (snd packet) (span_pointer span_id); a]
        [byte_pointer; span_pointer span_id; ulong]
        [Vptr b ofs; Vptr s pos; Vlong (word (4 + i))].

Definition read_offset (text : string) (cursor index : operand) base idx displacement :=
  text = String.append "(long long) (" (String.append (fst cursor)
    (String.append " + " (String.append (fst index) ") * 1LL"))) /\
  recorded cursor "unsigned long long" /\ recorded index "unsigned long long" /\
  forall ge e cp le m,
    PTree.get (snd cursor) le = Some (Vlong (word base)) ->
    PTree.get (snd index) le = Some (Vlong (word idx)) ->
    eval_expr ge e cp le m
      (Ebinop Omul
        (Ecast (Ebinop Oadd (Etempvar (snd cursor) ulong) (Etempvar (snd index) ulong) ulong) slong)
        (Econst_long Int64.one slong) slong) (Vlong displacement).

Lemma eval_offset text cursor index base idx :
  text = String.append "(long long) (" (String.append (fst cursor)
    (String.append " + " (String.append (fst index) ") * 1LL"))) ->
  recorded cursor "unsigned long long" -> recorded index "unsigned long long" ->
  represented base -> represented idx ->
  read_offset text cursor index base idx (word (base + idx)).
Proof.
  intros printed cur ind rb ri. split; [exact printed |].
  split; [exact cur |]. split; [exact ind |]. intros ge e cp le m lhs rhs.
  assert (sum : Int64.add (word base) (word idx) = word (base + idx)).
  { unfold word. rewrite Int64.add_unsigned, (Int64.unsigned_repr _ rb), (Int64.unsigned_repr _ ri),
      Nat2Z.inj_add. reflexivity. }
  eapply eval_Ebinop with (v1 := Vlong (word (base + idx))) (v2 := Vlong Int64.one).
  - eapply eval_Ecast with (v1 := Vlong (word (base + idx)));
      [| cbn; unfold sem_cast; cbn; destruct Archi.ptr64; reflexivity].
    eapply eval_Ebinop; [apply eval_Etempvar; exact lhs | apply eval_Etempvar; exact rhs |].
    cbn. unfold sem_binarith, sem_cast. cbn.
    destruct Archi.ptr64; exact (f_equal (fun x => Some (Vlong x)) sum).
  - apply eval_Econst_long.
  - cbn. unfold sem_mul, sem_binarith, sem_cast. cbn.
    destruct Archi.ptr64; exact (f_equal (fun x => Some (Vlong x)) (Int64.mul_one (word (base + idx)))).
Qed.

(* The typed address and load builtins must implement the block projection
   below. Their external calls are not part of expression evaluation. *)
Theorem checksum_read inp i arena size :
  evaluate_length extracted_length inp = true -> (i <? pi_raw_len inp) = true ->
  Layout.represents size (pi_packet inp) -> (arena + size <= 2 ^ 36)%N ->
  pi_pkt_len inp <= List.length (pi_packet_bytes inp) ->
  (forall j, j < pi_pkt_len inp -> packet_byte inp j < 256) ->
  let span := pi_packet inp in
  let address := (arena + Layout.logical_base span + N.of_nat (4 + i))%N in
  read_arguments "{pointers_expr}" {pointers_1} {pointers_2} {index_temp} i /\
  nth_error (pi_packet_bytes inp) (4 + i) = Some (packet_byte inp (4 + i)) /\
  Int.unsigned (Int.repr (Z.of_nat (packet_byte inp (4 + i)))) = Z.of_nat (packet_byte inp (4 + i)) /\
  exists displacement,
    read_offset "{read_offset_expr}" {read_offset_1} {read_offset_2}
      (N.to_nat (Layout.cursor span)) (4 + i) displacement /\
    (Z.of_N arena + Int64.signed displacement = Z.of_N address)%Z /\
    (arena <= address < arena + size)%N /\
    forall m block cp,
      (forall j, j < pi_pkt_len inp ->
        Mem.load AST.Mint8unsigned m block
          (Z.of_N (arena + Layout.logical_base span + N.of_nat j)) cp =
        Some (Vint (Int.repr (Z.of_nat (packet_byte inp j))))) ->
      Mem.load AST.Mint8unsigned m block (Z.of_N arena + Int64.signed displacement) cp =
        Some (Vint (Int.repr (Z.of_nat (packet_byte inp (4 + i))))).
Proof.
  intros valid selected layout bound present octets span address.
  destruct (checksum_addition inp i valid selected) as [[_ [_ [declared addition]]] inside].
  split.
  - split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [exact declared |].
    intros ge e cp le m id b ofs s pos backing packet index.
    destruct (addition ge e cp le m index) as [a [printed evaluated]].
    exists a. split; [exact printed |].
    eapply eval_Econs; [apply eval_Etempvar; exact backing | reflexivity |].
    eapply eval_Econs; [apply eval_Etempvar; exact packet | reflexivity |].
    inversion printed; subst a.
    eapply eval_Econs; [exact evaluated | cbn; unfold sem_cast; cbn; destruct Archi.ptr64; reflexivity |].
    apply eval_Enil.
  - split; [unfold packet_byte; apply nth_error_nth'; lia |].
    split.
    { apply Int.unsigned_repr. specialize (octets _ inside).
      change Int.max_unsigned with 4294967295%Z. lia. }
    assert (available : (N.of_nat (4 + i) < Layout.length span)%N).
    { unfold pi_pkt_len in inside. unfold span. lia. }
    destruct (Layout.represented_backing_byte arena size span _ layout bound available)
      as [same [in_arena small]].
    exists (word (N.to_nat (Layout.cursor span) + (4 + i))).
    split.
    + apply eval_offset; [reflexivity | reflexivity | reflexivity | |]; unfold represented;
        change Int64.max_unsigned with 18446744073709551615%Z; lia.
    + assert (exact_offset :
        (Z.of_N arena + Int64.signed (word (N.to_nat (Layout.cursor span) + (4 + i))) = Z.of_N address)%Z).
      { unfold word, address. rewrite Int64.signed_repr; [lia |].
        change Int64.min_signed with (-9223372036854775808)%Z.
        change Int64.max_signed with 9223372036854775807%Z. lia. }
      rewrite exact_offset. split; [reflexivity |]. split; [unfold address; lia |].
      intros m block cp bytes. apply bytes. exact inside.
Qed.
"""


def _bind_sites(core: Record, lowering: Record, emitted: list[Record], dump: bytes,
                temporaries: dict[str, Record]) -> tuple[list[Record], str]:
    """Join the source and dump spans to operands in the compiler's typed record."""
    package = cast("Record", core["source_package"])
    for key in ("source_sha256", "syntax_sha256", "gallina_sha256", "lowered_c_sha256"):
        if lowering[key] != package["elaboration_sha256" if key == "gallina_sha256" else key]:
            raise ValueError(f"packet Clight {key} differs from the checked source package")
    sites = cast("list[Record]", core["guarded_usize_add_sites"])
    guards = cast("list[Record]", lowering["partial_word_guards"])
    roles = ("index", "packet", "destination")
    consumers = ("holdfast_span_read", "pkt.Length", "dst.Length")
    proof = _PROOF
    joined: list[Record] = []
    declarations: dict[int, str] = {}

    def operand(name: str) -> str:
        # Only names captured by the dump grammar may enter the generated proof.
        entry = temporaries.get(name, {})
        ident, ty = entry.get("value_id"), entry.get("type")
        if (type(ident) is not int or not 0 < ident < 2**63 or ident in declarations
                or ty not in ("unsigned long long", "unsigned char", "unsigned char *", "struct holdfast_span_byte *")):
            raise ValueError(f"packet Clight missing, aliased or unsupported operand {name}")
        declarations[ident] = f'({ident}%positive, ("{name}", "{ty}"))'
        return f'("{name}", {ident}%positive)'

    for index, (role, site, guard, target) in enumerate(zip(roles, sites, guards, emitted, strict=True)):
        keys = ("declaration", "span", "operand_spans", "width", "c_expression", "guard_theorems")
        if (any(site[key] != guard[key] for key in keys)
                or site["site_index"] != index or target["site_index"] != index
                or target["declaration"] != site["declaration"] or target["consumer"] != consumers[index]
                or site["c_expression"] != f"(4UL + {target['operand']})"):
            raise ValueError(f"packet Clight {role} addition differs from the checked guard")
        start, end = cast("list[int]", target["span"])
        temp = cast("str", target["temporary"])
        if (not 0 <= start < end <= len(dump) or not re.fullmatch(_TEMP, temp)
                or dump[start:end] != f"4LLU + {temp}".encode("ascii")):
            raise ValueError(f"packet Clight {role} expression differs from its retained span")
        proof = proof.replace("{" + role + "_expr}", dump[start:end].decode("ascii"))
        proof = proof.replace("{" + role + "_temp}", operand(temp))
        spans = cast("dict[str, list[int]]", target["expression_spans"])
        if spans.keys() != _EXPRESSIONS[index].keys():
            raise ValueError(f"packet Clight {role} expression inventory differs")
        for label, pattern in _EXPRESSIONS[index].items():
            begin, stop = spans[label]
            match = re.fullmatch(pattern, dump[begin:stop].decode("ascii"))
            if not 0 <= begin < stop <= len(dump) or match is None:
                raise ValueError(f"packet Clight {label} differs from its retained span")
            proof = proof.replace("{" + label + "_expr}", match[0])
            for number, name in enumerate(match.groups(), 1):
                proof = proof.replace("{" + label + f"_{number}" + "}", operand(name))
        joined.append({
            "guard": site, "clight": target,
            "theorem": "checksum_addition" if index == 0 else "length_additions",
            "guard_theorem": "checksum_guards" if index == 0 else "length_guards",
            **({"read_theorem": "checksum_read"} if index == 0 else {}),
        })
    table = ";\n   ".join(declarations[key] for key in sorted(declarations))
    return joined, proof.replace("{declarations}", table)


def _stage_sources(compiler: Path, work: Path) -> dict[str, str]:
    sources = {}
    for folder, names in _UNITS.items():
        (work / folder).mkdir(parents=True, exist_ok=True)
        for name in names.split():
            rel = f"{folder}/{name}.v"
            source = (compiler / rel).read_bytes()
            sources[rel] = sha256_bytes(source)
            (work / rel).write_bytes(source)
    if json_digest(sources) != _CLOSURE:
        raise ValueError("Q39 Clight source closure differs from the reviewed compiler")
    return sources


def _run(work: Path, command: list[str], *, refusal: str | None = None) -> str:
    solver_ledger.check_prover_flags(command)
    environment = rocq_cache.scrubbed_checker_env(extra_path=Path(proofenv.rocq_command()[0]).parent)
    for name in ("MAKEFLAGS", "MAKEFILES", "MFLAGS", "GNUMAKEFLAGS"):
        environment.pop(name, None)
    result = subprocess.run(command, cwd=work, env=environment, text=True, encoding="utf-8",
                            capture_output=True, timeout=1200, check=False)
    if refusal is not None:
        if (result.returncode <= 0 or "Unable to unify" not in result.stderr
                or refusal not in result.stderr):
            raise ValueError(f"expected Clight expression equality failure for {refusal}")
    elif result.returncode:
        raise ValueError(f"packet Clight {command[0]} failed:\n{(result.stdout + result.stderr)[-1800:]}")
    return result.stdout + "\n" + result.stderr if "-silent" in command else result.stdout


def _check_refusals(work: Path, rocq: list[str], proof: str) -> None:
    """Change one retained expression at a time and require a localized equality failure."""
    # Exchange only the first sum's identifier with the other extent's word.
    packet, destination = re.findall(rf'agrees "4LLU \+ {_TEMP}" \("({_TEMP})", ([0-9]+)%positive\)',
                                     proof.split("Theorem checksum_addition", 1)[0])
    for before, after, refusal in (
        ('agrees "4LLU + $', 'agrees "5LLU + $', "5LLU + $__vos_typed_"),
        ("_result > 4LLU", "_result < 4LLU", "_result < 4LLU"),
        ("_result) * 1LL", "_result) * 2LL", "_result) * 2LL"),
        (f'"{packet[0]}", {packet[1]}%positive', f'"{packet[0]}", {destination[1]}%positive', packet[0]),
    ):
        changed = proof.replace(before, after, 1)
        (work / "Changed.v").write_bytes(changed.encode())
        _run(work, [*rocq, "-q", *_ROOTS, "Changed.v"], refusal=refusal)


def _context(work: Path, modules: list[str]) -> list[str]:
    """Recursively check every named root and its imports in a single kernel run."""
    from toolchain import packet_clight_instance

    context = _run(work, [*proofenv.rocqchk_command(), "-silent", "-o", *_ROOTS, *modules])
    return solver_ledger.audit_rocqchk_context(context, allowed_axioms=packet_clight_instance.assumptions(_LOADED))


def _theorems(work: Path, rocq: list[str], module: str, expected: dict[str, tuple[str, ...]]) -> Record:
    from toolchain import packet_clight_instance

    # Load the linked compiler context once per unit. Keep a separate assumption
    # policy and the identical printed statement bytes for each theorem.
    audits = []
    if expected:
        script = f"Require Import {module}.\nSet Printing All.\n" + "".join(
            f'Goal True. Proof. idtac "HoldFastAudit {theorem}". exact I. Qed.\n'
            f"Print Assumptions {theorem}.\nCheck @{theorem}.\n" for theorem in expected
        )
        (work / "UnitAudit.v").write_bytes(script.encode())
        prefix, *audits = _run(work, [*rocq, "UnitAudit.v"]).split("HoldFastAudit ")
        if prefix or len(audits) != len(expected):
            raise ValueError(f"incomplete {module} assumption audit")
    assumptions = {}
    statements = {}
    for (theorem, axioms), block in zip(expected.items(), audits, strict=True):
        label, _, audit = block.partition("\n")
        reading, sep, statement = audit.partition(f"\n{theorem}\n")
        if label != theorem or not sep or not statement.strip().startswith(":"):
            raise ValueError(f"missing {module} statement for {theorem}")
        assumptions[theorem] = solver_ledger.audit_linked([(reading, 1)], packet_clight_instance.assumptions(axioms))
        statements[theorem] = sha256_bytes(statement.encode())
    return {
        "statement_sha256": statements,
        "theorem_assumptions": assumptions,
    }


def _compile(work: Path, compiler: Path, units: list[tuple[str, bytes]], proof: str) -> Record:
    from toolchain import packet_clight_instance

    sources = _stage_sources(compiler, work)
    if (instance := packet_clight_instance.active.get()) is not None:
        events = work / "common/Events.v"
        staged = instance.stage(events.read_bytes())
        events.write_bytes(staged)
        sources["common/Events.v"] = sha256_bytes(staged)
    rocq = proofenv.rocq_command()
    checker = proofenv.rocqchk_command()
    version = _run(work, [rocq[0], "-v"])
    solver_ledger.check_prover_version(version, locked=True)
    for filename, data in [*units, ("PacketClight.v", proof.encode())]:
        text = data.decode("utf-8")
        if solver_ledger.ledger(text):
            raise ValueError(f"packet Clight input {filename} declares solver assumptions")
    unit_digests = rocq_cache.materialize_units(work, units)
    _run(work, [rocq[0], "makefile", *_ROOTS, *sorted(sources), "-o", "Makefile"])
    _run(work, ["make", "-j", str(min(6, os.process_cpu_count() or 1)), "cfrontend/Clight.vo"])
    (work / "PacketClight.v").write_bytes(proof.encode())
    _run(work, [*rocq, "-q", *_ROOTS, "PacketClight.v"])
    _check_refusals(work, rocq, proof)
    audit = _theorems(work, [*rocq, "-q", *_ROOTS], "PacketClight", dict.fromkeys(_THEOREMS, _USED))
    return {
        "rocq_version": version.strip(), "rocq_sha256": file_sha256(Path(rocq[0])),
        "rocqchk_sha256": file_sha256(Path(checker[0])),
        "compiler_sources_sha256": sources, "unit_sha256": {**unit_digests, "PacketClight.v": sha256_bytes(proof.encode())},
        **audit,
        "changed_packet_offset_refused": True,
        "reversed_payload_limit_refused": True,
        "changed_read_stride_refused": True,
        "changed_temporary_id_refused": True,
    }


def _proof_inputs(root: Path) -> tuple[Record, list[tuple[str, bytes]]]:
    """Reconstruct the same units as the [source audit](packet_source_core.py#qualify_packet_source_core)."""
    source = parser.read_source(root / first_slice.EXAMPLE)
    with parser.cached_build(root) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
    checked = first_slice._elaborate_packet(source, parsed)
    operations: list[Record] = []
    lowered, _ = first_slice.lower_to_c(source, parsed, checked=checked, observations=operations)
    core = packet_source_core._extract_core_from_artifacts(source, parsed, checked, lowered, operations)
    erasure, _, _ = packet_source_core._module_erasure_units(root, core, checked)
    return core, [
        *erasure,
        *((name, (root / "tools/rocq" / name).read_bytes()) for name in packet_source_core.PACKET_PROOF_UNITS),
        ("PacketAuthoredBinding.v", packet_source_core._render_binding_rocq(core).encode()),
    ]


def _retained_dump(directory: Path, target: Record) -> bytes:
    path = packet_bundle.subject(directory, "first_slice/first_slice.light.c")
    with path.open("rb") as stream:
        dump = read_bounded(stream, _DUMP_LIMIT)
    if len(dump) > _DUMP_LIMIT or sha256_bytes(dump) != target["clight_sha256"]:
        raise ValueError("packet Clight dump changed or exceeds its size bound")
    return dump


def _recompile(work: Path, compiler: Path, core: Record, target: Record, dump: bytes) -> str:
    """Feed only regenerated source to the pinned compiler, including for a transported receipt."""
    source = work / "first_slice.c"
    source.write_bytes(bytes.fromhex(cast("str", core["lowered_c_hex"])))
    result = compiler_diff.compile_c([str(compiler), env.typed_ccomp_flag(), "-dclight"], source, work / "first_slice")
    if result.stream is None:
        raise ValueError(f"packet Clight recompilation failed: {result.output}")
    programs = cast("list[Record]", target["programs"])
    original = next(program for program in programs if program["name"] == "first_slice")
    if (result.preprocessed.source_sha256 != original["source_sha256"]
            or result.preprocessed.sha256 != original["preprocessed_sha256"]
            or result.stream_sha256 != target["asm_sha256"] or _retained_dump(work, target) != dump):
        raise ValueError("packet recompilation differs from the retained C, Clight or assembly")
    return result.preprocessed.sha256


def qualify(root: Path, receipt: Path, ccomp: Path) -> Record:
    """Consume a verified development receipt and replay the expression proofs in a separate kernel context."""
    compiler = ccomp.resolve(strict=True)
    if file_sha256(compiler) != _CCOMP:
        raise ValueError("packet Clight requires the reviewed Q39 compiler")
    portable = receipt.is_dir()
    binding = first_slice.verify_bindings(root, receipt, ccomp_path=compiler if portable else None)
    report_path = Path(cast("str", binding["receipt"]))
    digest = cast("str", binding["receipt_sha256"])
    _, report = packet_bundle.read_report(report_path, first_slice.RECEIPT_BYTES, digest)
    target = cast("Record", report["compcert_sail"])
    if target.get("available") is not True or target.get("ccomp_sha256") != _CCOMP:
        raise ValueError("packet Clight needs a receipt from the reviewed Q39 compiler")
    revision = cast("str", report["producer_revision"])
    closure = corpus.committed_source_closure(root, revision)
    inputs = cast("dict[str, str]", binding["inputs"])
    first_slice.verify_committed_inputs(root, inputs, closure)
    directory = report_path.parent / "artifacts" if portable else Path(cast("str", report["directory"]))
    dump = _retained_dump(directory, target)
    emitted = packet_clight_dump.addition_sites(dump)
    core, units = _proof_inputs(root)
    for name, data in units:
        if name in packet_source_core.PACKET_PROOF_UNITS and closure.get(f"tools/rocq/{name}") != sha256_bytes(data):
            raise ValueError(f"packet Clight proof {name} differs from the committed source")
    with tempfile.TemporaryDirectory(dir=first_slice._work_root(root), prefix="clight-") as tmp:
        preprocessed = _recompile(Path(tmp), compiler, core, target, dump)
        manifest, evidence = packet_clight_sites.replay(
            Path(tmp), compiler, _CCOMP, preprocessed, dump, cast("str", target["asm_sha256"]))
        temporaries = packet_clight_dump.typed_temporaries(dump, manifest)
        joined, proof = _bind_sites(core, cast("Record", report["lowering_provenance"]), emitted, dump, temporaries)
        replay = _compile(Path(tmp), compiler.parent, units, proof)
        replay["context_axioms"] = _context(Path(tmp), ["PacketClight"])
    if (file_sha256(compiler) != _CCOMP or file_sha256(report_path) != digest
            or file_sha256(directory / "first_slice/first_slice.light.c") != target["clight_sha256"]
            or first_slice._revision(root) != revision or corpus.committed_source_closure(root, revision) != closure):
        raise ValueError("packet Clight inputs changed during replay")
    first_slice.verify_committed_inputs(root, inputs, closure)
    return {
        "schema": 1, "scope": "holdfast-packet-clight-additions", "producer_revision": revision,
        "source_closure_sha256": json_digest(closure),
        "receipt_sha256": digest, "source_package": core["source_package"], "ccomp_sha256": _CCOMP,
        "clight_sha256": target["clight_sha256"], "assembly_sha256": target["asm_sha256"],
        "compiler_replayed": True, "sites": joined, "rocq": replay,
        "typed_record": evidence, "typed_temporaries": temporaries,
        "premises": [
            "The Q39 printer and typed record reflect the same Clight program in declaration order.",
            "The reconstructed nodes agree with unprinted expression annotations and the span struct tag.",
            "Each typed builtin supplies the represented source operand on the selected path.",
            "The length is a byte, span extents and the loop counter fit unsigned 64-bit words.",
            "The represented packet lies within a 36-bit arena and its full byte prefix matches readable CompCert memory.",
            "Typed address and load builtins must realize the proved displacement and byte projection.",
        ],
        "proof_replayed": True, "production_admission": False, "full_machine_refinement_closed": False,
        "missing_deployed_evidence": binding["missing_deployed_evidence"],
    }
