# SPDX-License-Identifier: Apache-2.0
"""Indexed collection iteration through loan analysis, Gallina replay and native lowering."""

import re
from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import loans, parser, rocq_cache, solver_ledger, sync_lowering
from toolchain.ast import HoldFastError
from toolchain.elaborate import elaborate
from toolchain.elaborate_types import Node

_FIXTURE = TOOLS / "tests/fixtures/indexed-lending.hf"


def _lending() -> None:
    source = _FIXTURE.read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
        checked = elaborate(source, parsed)
    declarations = cast("list[Node]", cast("Node", cast("object", parsed["ast"]))["declarations"])
    loop = loans.lower_function(declarations[0])
    [grant] = [node.event.loan for node in loop.graph.nodes if isinstance(node.event, loans.Borrow)]
    writes = [node.name for node in loop.graph.nodes
              if node.event == loans.Access(grant.place, "write", via=grant.name)]
    report = loans.analyze(loop.owners, loop.graph)
    ensure(len(writes) == 4 and {end for path in report.paths for end in path.restorations} == {
        loans.Restoration(node, grant.name, grant.parent, grant.place) for node in writes
    } and all(not path.issues and not path.retained_loans for path in report.paths),
        "all four exits must restore the element loan")
    lowered = sync_lowering.lower_module(source, parsed, checked=checked)
    driver = """
#include <string.h>
static struct holdfast_span_byte span(unsigned long base, unsigned long length) {
    return (struct holdfast_span_byte){ .base = base, .cursor = base, .length = length,
        .tag = 1, .perm_read = 1, .perm_write = 1 };
}
int main(void) {
    for (unsigned long n = 0; n <= 4; ++n) {
        for (unsigned long mask = 0; mask < 81; ++mask) {
            struct holdfast_span_byte dst = span(1, n), src = span(6, 4);
            unsigned char bank[11] = {41, 42, 43, 44, 45, 46, 0, 0, 0, 0, 47}, expected[11];
            unsigned long code = mask;
            for (unsigned long i = 0; i < 4; ++i) { bank[6 + i] = code % 3; code /= 3; }
            memcpy(expected, bank, sizeof bank);
            memcpy(expected + 1, bank + 6, n);
            CopyInto(bank, &dst, &src);
            if (memcmp(bank, expected, sizeof bank)) return 1;
            unsigned long first = 0;
            while (first < n && expected[1 + first] != 2) ++first;
            if (CountBefore(bank, &dst, 2) != first) return 2;
            unsigned long result = n;
            for (unsigned long i = 0; i < n; ++i) {
                unsigned char *p = expected + 1 + i;
                if (*p == 2) { *p = 9; result = i; break; }
                if (!i) { *p = 7; continue; }
                if (!*p) { *p = 8; break; }
                *p = 1;
            }
            if (MarkThroughHit(bank, &dst, 2) != result || memcmp(bank, expected, sizeof bank)) return 3;
        }
    }
    return 0;
}
"""
    sync_lowering.verify_lowered_c(lowered, driver)
    gallina = checked.gallina
    ensure(not solver_ledger.ledger(gallina), "indexed loops introduced a solver assumption")
    [mark, copy, count] = re.findall(
        r"^Definition (holdfast_d\d+_(?:MarkThroughHit|CopyInto|CountBefore)) :", gallina, re.MULTILINE,
    )
    proof = rf"""
From Stdlib Require Import Arith.PeanoNat Lists.List.
Import HoldFast_IndexedLending ListNotations.
Local Definition word := holdfast_int 0.
Local Definition index := holdfast_nat_to_usize.
Local Definition octet n := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Local Definition load := holdfast_Span_Read word.
Local Definition store := holdfast_Span_Write word.
Local Fixpoint copy_prefix dst src n :=
  match n with
  | O => dst
  | S i => store (copy_prefix dst src i) (index i) (load src (index i))
  end.
Local Definition copy_fold dst src n :=
  holdfast_NatFold (holdfast_Span word * unit)
    (fun i s => (store (fst s) (index i) (load src (index i)), tt)) (dst, tt) n.
Local Lemma copy_fold_correct : forall dst src n,
  copy_fold dst src n = (copy_prefix dst src n, tt).
Proof.
  intros dst src n. induction n as [|n IH]; [reflexivity|].
  change ((store (fst (copy_fold dst src n)) (index n) (load src (index n)), tt) =
          (store (copy_prefix dst src n) (index n) (load src (index n)), tt)).
  now rewrite IH.
Qed.
Theorem copy_index_and_frame : forall dst src k,
  let n := holdfast_int_to_nat 4 (holdfast_Span_Length word dst) in
  let post := {copy}_post_dst dst src in
  load post k = load (copy_prefix dst src n) k /\
  ((forall i, i < n -> holdfast_int_ne 4 (index i) k = true) -> load post k = load dst k).
Proof.
  intros dst src k n post.
  change (load (fst (copy_fold dst src n)) k = load (copy_prefix dst src n) k /\
    ((forall i, i < n -> holdfast_int_ne 4 (index i) k = true) ->
     load (fst (copy_fold dst src n)) k = load dst k)).
  rewrite copy_fold_correct. cbn [fst]. split; [reflexivity|].
  clear post. clearbody n. induction n as [|n IH]; intros outside; [reflexivity|].
  cbn [copy_prefix]. unfold load, store. rewrite holdfast_Span_Read_write_other_ne.
  - apply IH. intros i earlier. apply outside. now apply Nat.lt_lt_succ_r.
  - apply outside, Nat.lt_succ_diag_r.
Qed.
Local Definition observe a b c d n :=
  let initial := holdfast_mk_span word (index 7) (index n) true true true holdfast_bs_empty in
  let put s i v := store s (index i) (octet v) in
  let input := put (put (put (put initial 0 a) 1 b) 2 c) 3 d in
  let post := {mark}_post_values input (octet 2) in
  (holdfast_int_to_nat 4 ({count} input (octet 2)),
   holdfast_int_to_nat 4 ({mark} input (octet 2)),
   map (fun i => holdfast_int_to_nat 0 (load post (index i))) [0; 1; 2; 3]).
Example every_indexed_exit :
  [observe 0 4 2 3 0; observe 2 4 2 3 4; observe 0 4 2 3 4; observe 0 4 0 2 4; observe 0 4 2 3 2] =
  [(0, 0, [0; 4; 2; 3]); (0, 0, [9; 4; 2; 3]); (2, 2, [7; 1; 9; 3]);
   (3, 4, [7; 1; 8; 2]); (2, 2, [7; 1; 2; 3])].
Proof. vm_compute. reflexivity. Qed.
"""
    exports = [*solver_ledger.math_exports(gallina), "copy_index_and_frame", "every_indexed_exit"]
    audit = "".join(f"Print Assumptions {name}.\n" for name in exports)
    rocq_cache.replay_gallina("IndexedLending", gallina, proof + audit, expected_reports=len(exports),
                             audit_module="HoldFast_IndexedLending", separator="")


def _index_checks() -> None:
    source = _FIXTURE.read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        checked = source.replace(b"count = i + 1usize;", b"assert item == values[i]; count = i + 1usize;")
        elaborate(checked, parser.parse_source(compiled, checked, surface=True))
        for old, new, message in (
            (b"item = src[i];", b"i = 1usize;", "immutable binding 'i'"),
            (b"let i in dst", b"let item in dst", "duplicate or invalid collection index"),
            (b"let i in dst", b"let src in dst", "duplicate or invalid collection index"),
            (b"return values.Length;", b"return i;", "unknown or forward name"),
            (b"item = src[i];", b"item = dst[i];", "suspended Span owner"),
            (b"requires dst.Length <= src.Length", b"", "Span index"),
            (b"requires dst.Disjoint(src)", b"", "disjoint"),
            (b"item = 9u8;", b"values[i] = 9u8;", "suspended Span owner"),
            (b"item = 9u8;", b"i = 1usize;", "immutable binding 'i'"),
            (b"item = src[i];", b"let error = src[i + 1usize];", "Span index"),
            (b"count = i + 1usize;", b"item = 1u8;", "immutable binding 'item'"),
            (b"count = i + 1usize;", b"count = i;", "inductive step"),
            (b"let item, let i in values", b"let item, let i in 0usize .. values.Length", "requires collection"),
        ):
            ensure(source.count(old) == 1, f"lost mutation site {old!r}")
            mutated = source.replace(old, new)
            result = parser.parse_source(compiled, mutated, surface=True)
            with raises(HoldFastError, msg=f"accepted {new!r}") as failure:
                elaborate(mutated, result)
            ensure(failure.exception.kind in {"type", "name"} and message in failure.exception.message,
                   f"wrong refusal for {new!r} replacing {old!r}: {failure.exception}")


def _models() -> None:
    source = b"""module IterationModels;
public Nat Sum(Vec<Nat, 3> values)
{
    var total = 0;
    foreach (let n, let i in values) {
        total += i * n;
    }
    return total;
}
public Nat First(Seq<Nat> values, Nat key)
{
    foreach (in n, let i in values) {
        if (n == key) { return i; }
    }
    return values.Count;
}
public usize Last(in Slots<byte, 4> values)
    ~> reads(values)
    requires values.CanRead
{
    var position = values.LiveCount;
    foreach (in item, let i in values) {
        if (item == 7u8) { position = i; }
    }
    return position;
}
public Nat Empty()
{
    var total = 0;
    foreach (let n, let i in Seq.Empty<Nat>()) {
        total += i + n;
    }
    return total;
}
public Unit Shift(ref Vec<Nat, 3> values)
{
    foreach (ref item, let i in values) { item += i; }
}
public usize Replace(ref Slots<byte, 4> values, byte key)
    ~> writes(values)
    requires values.CanRead && values.CanWrite
{
    foreach (ref item, let i in values) {
        if (item == key) { item = 8u8; return i; }
    }
    return values.LiveCount;
}
public Unit Rewrite(ref Slots<byte, 4> values)
    ~> writes(values)
    requires values.CanRead && values.CanWrite
{
    var first = 3u8;
    foreach (ref item, let i in values) {
        item = if (i == 0usize) first else 4u8;
    }
}
"""
    with parser.cached_build(TOOLS.parent) as compiled:
        gallina = elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina
        invalid = source.replace(b"total += i + n;", b"i = 1;")
        with raises(HoldFastError) as failure:
            elaborate(invalid, parser.parse_source(compiled, invalid, surface=True))
        ensure("immutable binding 'i'" in failure.exception.message, f"zero-trip loop hid a bad binding: {failure.exception}")
    [total, first, last, empty, shift, replace, rewrite] = re.findall(
        r"^Definition (holdfast_d\d+_(?:Sum|First|Last|Empty|Shift|Replace|Rewrite)) :", gallina, re.MULTILINE,
    )
    proof = rf"""
Import HoldFast_IterationModels.
Local Definition seq := holdfast_Seq_Cons nat 9 (holdfast_Seq_Cons nat 6 (holdfast_Seq_Empty nat)).
Local Definition idx := holdfast_nat_to_usize.
Local Definition byte n := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Local Definition slots := holdfast_Slots_AllocVacant (holdfast_int 0) 4 (idx 0).
Local Definition push s i n := holdfast_Slots_Write (holdfast_int 0) 4 s (idx i) (byte n).
Local Definition pair := push (push slots 0 5) 1 7.
Example natural_and_live_indices :
  {total} (1, (4, (5, tt))) = 14 /\ {first} seq 6 = 1 /\ {first} seq 1 = 2 /\
  {last} slots = idx 0 /\ {last} (push slots 0 5) = idx 1 /\
  {last} (push (push slots 0 7) 1 7) = idx 1 /\ {empty} tt = 0 /\
  {shift}_post_values (1, (4, (5, tt))) = (1, (5, (7, tt))) /\
  {replace} pair (byte 7) = idx 1 /\ {replace} pair (byte 6) = idx 2 /\
  {replace}_post_values pair (byte 7) = push pair 1 8 /\
  {rewrite}_post_values pair = push (push slots 0 3) 1 4 /\
  {rewrite}_post_values slots = slots.
Proof. vm_compute. repeat split; reflexivity. Qed.
"""
    ensure(not solver_ledger.ledger(gallina), "model iteration introduced a solver assumption")
    exports = [*solver_ledger.math_exports(gallina), "natural_and_live_indices"]
    audit = "".join(f"Print Assumptions {name}.\n" for name in exports)
    rocq_cache.replay_gallina("IterationModels", gallina, proof + audit, expected_reports=len(exports),
                             audit_module="HoldFast_IterationModels", separator="")


def cases() -> list[Case]:
    return [
        Case("indexed element and exit observations in Rocq and C11", _lending, lane="toolchain"),
        Case("indexed loop syntax, bounds, scope, invariants and exclusive lending", _index_checks, lane="toolchain"),
        Case("concrete vector, empty sequence, symbolic sequence and live slot indices", _models, lane="toolchain"),
    ]
