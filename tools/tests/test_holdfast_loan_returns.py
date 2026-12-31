# SPDX-License-Identifier: Apache-2.0
"""Replay shared views and their owner states on source control-flow paths."""

import contextlib
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import diagnostic_session, loans, parser, proofenv, rocq_cache, solver_ledger
from toolchain.ast import DiagnosticRule, HoldFastError
from toolchain.elaborate import elaborate, elaborate_package
from toolchain.elaborate_borrows import _BorrowMixin
from toolchain.elaborate_types import Node

INDEPENDENT_CASES = True


def _replay_view_proof(gallina: str, proof: str, module: str, theorems: list[str], *,
                       batch: rocq_cache.BatchChecker | None = None, audit_module: str | None = None) -> None:
    entries = solver_ledger.ledger(gallina)
    ensure(not entries, "view return depended on a solver assumption")
    exports = [*solver_ledger.math_exports(gallina), *theorems]
    audit = "".join(f"Print Assumptions {name}.\n" for name in exports)
    rocq_cache.replay_gallina(
        module,
        gallina,
        proof + audit,
        expected_reports=len(exports),
        audit_module=audit_module if audit_module is not None else f"HoldFast_{module}",
        entries=entries,
        separator="",
        batch=batch,
        prefix="holdfast-view-return-",
    )


def _conditional_view_return(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = (TOOLS / "tests" / "fixtures" / "conditional-view-return.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        gallina = elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina
        disjoint = source.replace(b"i < 4usize", b"i < 4usize && i != 0usize").replace(
            b"        return Ok", b"        values[0usize] = 9u8;\n        return Ok",
        )
        wide = disjoint.replace(b"i < 4usize && i != 0usize", b"i < 3usize && i > 0usize").replace(
            b"i, 1usize", b"i, 2usize",
        )
        for candidate in (disjoint, wide):
            elaborate(candidate, parser.parse_source(compiled, candidate, surface=True))
        direct_slice = source.replace(b"values.Slice(i, 1usize).ReadOnly()", b"values.Slice(i, 1usize)")
        conflict = "cannot prove returned slice is disjoint from an update to 'values'"
        for candidate, update, message in (
            (source, b"values.Restore(selected);", "already restored"),
            (source, b"values[i] = 9u8;", conflict),
            (direct_slice, b"values[i] = 9u8;", conflict),
        ):
            invalid = candidate.replace(b"        return Ok", b"        " + update + b"\n        return Ok")
            parsed = parser.parse_source(compiled, invalid, surface=True)
            with raises(HoldFastError, msg="the returned view outlived a conflicting owner update") as failure:
                elaborate(invalid, parsed)
            error = failure.exception
            return_line = next(number for number, line in enumerate(invalid.splitlines(), 1) if b"return Ok" in line)
            ensure(error.kind == "type" and error.line == return_line and message in error.message,
                   f"wrong refusal for an invalid returned view: {error}")

    [client] = re.findall(r"^Definition (holdfast_d\d+_InspectOrReset) :", gallina, re.MULTILINE)
    [projection] = re.findall(r"^Definition (holdfast_d\d+_ByteView_Bytes) :", gallina, re.MULTILINE)
    proof = rf"""
Import HoldFast_ConditionalViewReturn.
Local Definition trial_index (n : nat) := holdfast_mk_int 4 (holdfast_nat_to_bits 64 n).
Local Definition trial_byte (n : nat) := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Local Definition trial_read := holdfast_Span_Read (holdfast_int 0).
Local Definition observed_byte values i :=
  match {client} values i with
  | inr loan => Some (trial_read ({projection} loan) (trial_index 0))
  | inl _ => None
  end.
Local Definition in_bounds i := holdfast_int_lt 4 i (trial_index 4).

Theorem conditional_view_and_writeback : forall values i,
  (in_bounds i = true ->
    observed_byte values i = Some (trial_read values i) /\
    {client}_post_values values i = values) /\
  (in_bounds i = false ->
    observed_byte values i = None /\
    trial_read ({client}_post_values values i) (trial_index 0) = trial_byte 8) /\
  (forall k, holdfast_int_ne 4 (trial_index 0) k = true ->
    trial_read ({client}_post_values values i) k = trial_read values k).
Proof.
  intros values i.
  unfold observed_byte, {client}, {client}_post_values. cbv beta.
  match goal with
  | |- context [if ?guard then _ else _] => destruct guard eqn:decision
  end.
  all: match type of decision with
       | _ = ?outcome => change (in_bounds i = outcome) in decision
       end; rewrite decision.
  - split; [| split; [discriminate | reflexivity]]. intros _. split; reflexivity.
  - split; [discriminate | split].
    + intros _. split; [reflexivity | apply holdfast_Span_Read_write_same].
    + intros k outside. now apply holdfast_Span_Read_write_other_ne.
Qed.

Local Definition trial_span :=
  holdfast_Span_Write _ (holdfast_mk_span (holdfast_int 0) (trial_index 11)
    (trial_index 4) true true true holdfast_bs_empty) (trial_index 3) (trial_byte 42).
Example conditional_view_entry_is_inhabited :
  holdfast_Span_CanRead _ trial_span = true /\
  holdfast_Span_CanWrite _ trial_span = true /\
  holdfast_Span_Length _ trial_span = trial_index 4 /\
  observed_byte trial_span (trial_index 3) = Some (trial_byte 42) /\
  observed_byte trial_span (trial_index 4) = None.
Proof. repeat split; reflexivity. Qed.
"""
    _replay_view_proof(gallina, proof, "ConditionalViewReturn", [
        "conditional_view_and_writeback", "conditional_view_entry_is_inhabited",
    ], batch=batch)


def _branch_view_last_use(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = (TOOLS / "tests" / "fixtures" / "branch-view-last-use.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        gallina = elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina
        for read, site, prefix in (
            (b"selected[0usize]", b"selected[0usize]", b""),
            (b"selected.Model[0usize]", b"selected.Model", b""),
            (b"ReadElement(in selected[0usize])", b"selected[0usize]",
             b"private byte ReadElement(in byte value) { return value; }\n\n"),
        ):
            candidate = source.replace(b"selected[0usize]", read).replace(
                b"public byte ObserveAndWrite", prefix + b"public byte ObserveAndWrite",
            )
            elaborate(candidate, parser.parse_source(compiled, candidate, surface=True))
            for invalid, access in (
                (candidate.replace(
                    b"        let observed = " + read + b";\n        values[i] = 9u8;",
                    b"        values[i] = 9u8;\n        let observed = " + read + b";",
                ), b"let observed = " + read),
                (candidate.replace(b"values[0usize] = 8u8;", b"values[i] = 8u8;"), b"return " + read),
            ):
                tree = parser.parse_source(compiled, invalid, surface=True)
                with raises(HoldFastError, msg="a read through an overlapping branch write was accepted") as failure:
                    elaborate(invalid, tree)
                error = failure.exception
                line, row = next((n, row) for n, row in enumerate(invalid.splitlines(), 1) if access in row)
                ensure(error.kind == "type" and (error.line, error.column) == (line, row.index(site) + 1)
                       and "cannot prove Span view read is disjoint from an update to 'values'" in error.message,
                       f"wrong refusal for a live slice read: {error}")

        whole = source.replace(b"values.Slice(i, 1usize).ReadOnly()", b"values.ReadOnly()").replace(
            b"selected[0usize]", b"selected[i]",
        )
        valid_whole = whole.replace(b"        values[0usize] = 8u8;\n", b"")
        elaborate(valid_whole, parser.parse_source(compiled, valid_whole, surface=True))
        with raises(HoldFastError, msg="a live read-only view of the full owner survived an overlapping write") as failure:
            elaborate(whole, parser.parse_source(compiled, whole, surface=True))
        ensure(failure.exception.kind == "type"
               and "cannot prove Span view read is disjoint from an update to 'values'" in failure.exception.message,
               f"wrong refusal for a live full-owner view: {failure.exception}")

        live_read = b"        return selected[0usize];"
        iteration = source.replace(live_read, b"""        var observed = 0u8;
        foreach (let element in selected) {
            observed = element;
        }
        return observed;""")
        copy = source.replace(
            b"ref Span<byte> values, usize i", b"ref Span<byte> values, ref Span<byte> dest, usize i",
        ).replace(b"~> writes(values)", b"~> writes(values, dest)").replace(
            b"    requires i < 4usize",
            b"    requires i < 4usize\n    requires dest.CanRead && dest.CanWrite\n"
            b"    requires dest.Length == 1usize\n    requires values.Disjoint(dest)",
        ).replace(live_read, b"        dest.CopyPrefix(selected, 1usize);\n        return dest[0usize];")
        for candidate, access in ((iteration, b"in selected"), (copy, b"dest.CopyPrefix")):
            elaborate(candidate, parser.parse_source(compiled, candidate, surface=True))
            invalid = candidate.replace(b"values[0usize] = 8u8;", b"values[i] = 8u8;")
            with raises(HoldFastError, msg="a range read ignored an overlapping owner write") as failure:
                elaborate(invalid, parser.parse_source(compiled, invalid, surface=True))
            error = failure.exception
            line = next(n for n, row in enumerate(invalid.splitlines(), 1) if access in row)
            ensure(error.kind == "type" and error.line == line
                   and "cannot prove Span view read is disjoint from an update to 'values'" in error.message,
                   f"wrong refusal for a live Span view in a range read: {error}")

        constant = b"""module GlobalIndexedBorrow;
private const Vec<Nat,1> Tag = "A";
private Nat ReadElement(in Nat value) { return value; }
public Nat ReadTag() { return ReadElement(in Tag[0]); }
"""
        elaborate(constant, parser.parse_source(compiled, constant, surface=True))

    [client] = re.findall(r"^Definition (holdfast_d\d+_ObserveAndWrite) :", gallina, re.MULTILINE)
    proof = rf"""
Import HoldFast_BranchViewLastUse.
Local Definition trial_index (n : nat) := holdfast_mk_int 4 (holdfast_nat_to_bits 64 n).
Local Definition trial_byte (n : nat) := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Local Definition trial_read := holdfast_Span_Read (holdfast_int 0).
Local Definition trial_write := holdfast_Span_Write (holdfast_int 0).
Local Definition nonzero i := holdfast_int_ne 4 i (trial_index 0).

Theorem branch_view_observation_and_restoration : forall values i read_first,
  {client} values i read_first = trial_read values i /\
  {client}_post_values values i read_first =
    if read_first then trial_write values i (trial_byte 9)
    else if nonzero i then trial_write values (trial_index 0) (trial_byte 8)
    else values.
Proof.
  intros values i read_first.
  unfold {client}, {client}_post_values, nonzero. cbv beta.
  destruct read_first; split; try reflexivity.
  match goal with
  | |- context [if ?guard then _ else _] => destruct guard eqn:decision
  end.
  all: try reflexivity.
  all: match type of decision with
       | _ = ?outcome => change (holdfast_int_ne 4 i (trial_index 0) = outcome) in decision
       end; rewrite decision; reflexivity.
Qed.

Theorem branch_view_frame : forall values i read_first k,
  (read_first = true -> holdfast_int_ne 4 i k = true) ->
  (read_first = false -> nonzero i = true -> holdfast_int_ne 4 (trial_index 0) k = true) ->
  trial_read ({client}_post_values values i read_first) k = trial_read values k.
Proof.
  intros values i read_first k after_read before_read.
  rewrite (proj2 (branch_view_observation_and_restoration values i read_first)).
  destruct read_first.
  - apply holdfast_Span_Read_write_other_ne. now apply after_read.
  - destruct (nonzero i) eqn:separate.
    + apply holdfast_Span_Read_write_other_ne. now apply before_read.
    + reflexivity.
Qed.

Local Definition trial_span :=
  trial_write (holdfast_mk_span (holdfast_int 0) (trial_index 11)
    (trial_index 4) true true true holdfast_bs_empty) (trial_index 2) (trial_byte 42).
Example branch_view_entry_is_inhabited :
  holdfast_Span_CanRead _ trial_span = true /\
  holdfast_Span_CanWrite _ trial_span = true /\
  holdfast_Span_Length _ trial_span = trial_index 4 /\
  holdfast_int_lt 4 (trial_index 2) (trial_index 4) = true /\
  {client} trial_span (trial_index 2) true = trial_byte 42 /\
  {client} trial_span (trial_index 2) false = trial_byte 42 /\
  trial_read ({client}_post_values trial_span (trial_index 2) true) (trial_index 2) = trial_byte 9 /\
  trial_read ({client}_post_values trial_span (trial_index 2) false) (trial_index 0) = trial_byte 8.
Proof. repeat split; reflexivity. Qed.
"""
    _replay_view_proof(gallina, proof, "BranchViewLastUse", [
        "branch_view_observation_and_restoration", "branch_view_frame", "branch_view_entry_is_inhabited",
    ], batch=batch)


def _joined_view_return(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = (TOOLS / "tests" / "fixtures" / "joined-view-return.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        gallina = elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina
        before_borrow = source.replace(b"        let selected", b"        if (i == 0usize) { values[i] = 7u8; }\n        let selected")
        elaborate(before_borrow, parser.parse_source(compiled, before_borrow, surface=True))
        for candidate, write, conflict in (
            (source, b"values[1usize] = 8u8;", b"values[0usize] = 8u8;"),
            (source, b"values[0usize] = 9u8;", b"values[i] = 9u8;"),
            (before_borrow, b"values[0usize] = 9u8;", b"values[i] = 9u8;"),
        ):
            invalid = candidate.replace(write, conflict)
            parsed = parser.parse_source(compiled, invalid, surface=True)
            with raises(HoldFastError, msg="a join hid a write into the returned view") as failure:
                elaborate(invalid, parsed)
            error = failure.exception
            return_line = next(number for number, line in enumerate(invalid.splitlines(), 1) if b"return Ok" in line)
            ensure(error.kind == "type" and error.line == return_line
                   and "cannot prove returned slice is disjoint from an update to 'values'" in error.message,
                   f"wrong refusal for an overlapping branch write: {error}")

    [client] = re.findall(r"^Definition (holdfast_d\d+_InspectAndPatch) :", gallina, re.MULTILINE)
    [projection] = re.findall(r"^Definition (holdfast_d\d+_ByteView_Bytes) :", gallina, re.MULTILINE)
    proof = rf"""
Import HoldFast_JoinedViewReturn.
Local Definition trial_index (n : nat) := holdfast_mk_int 4 (holdfast_nat_to_bits 64 n).
Local Definition trial_byte (n : nat) := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Local Definition trial_read := holdfast_Span_Read (holdfast_int 0).
Local Definition observed_byte values i :=
  match {client} values i with
  | inr loan => Some (trial_read ({projection} loan) (trial_index 0))
  | inl _ => None
  end.
Local Definition in_bounds i := holdfast_int_lt 4 i (trial_index 4).
Local Definition index_zero i := holdfast_int_eq 4 i (trial_index 0).
Local Definition written_index i := trial_index (if index_zero i then 1 else 0).
Local Definition written_byte i := trial_byte (if index_zero i then 8 else 9).

Theorem joined_view_and_writeback : forall values i,
  (in_bounds i = true ->
    observed_byte values i = Some (trial_read values i) /\
    trial_read ({client}_post_values values i) (written_index i) = written_byte i /\
    (forall k, holdfast_int_ne 4 (written_index i) k = true ->
      trial_read ({client}_post_values values i) k = trial_read values k)) /\
  (in_bounds i = false -> observed_byte values i = None /\ {client}_post_values values i = values).
Proof.
  intros values i. unfold observed_byte, {client}, {client}_post_values. cbv beta.
  match goal with
  | |- context [if ?guard then _ else _] => destruct guard eqn:decision
  end.
  all: match type of decision with
       | _ = ?outcome => change (in_bounds i = outcome) in decision
       end; rewrite decision.
  - split; [|discriminate]. intros _. split; [reflexivity|].
    match goal with
    | |- context [if ?guard then _ else _] => destruct guard eqn:zero
    end.
    all: match type of zero with
         | _ = ?outcome => change (index_zero i = outcome) in zero
         end; unfold written_index, written_byte; rewrite zero;
      split; [apply holdfast_Span_Read_write_same | intros k outside; now apply holdfast_Span_Read_write_other_ne].
  - split; [discriminate | intros _; split; reflexivity].
Qed.

Local Definition trial_span :=
  holdfast_Span_Write _ (holdfast_mk_span (holdfast_int 0) (trial_index 11)
    (trial_index 4) true true true holdfast_bs_empty) (trial_index 0) (trial_byte 42).
Example joined_view_entry_is_inhabited :
  holdfast_Span_CanRead _ trial_span = true /\
  holdfast_Span_CanWrite _ trial_span = true /\
  holdfast_Span_Length _ trial_span = trial_index 4 /\
  observed_byte trial_span (trial_index 0) = Some (trial_byte 42) /\
  observed_byte trial_span (trial_index 4) = None.
Proof. repeat split; reflexivity. Qed.
"""
    _replay_view_proof(gallina, proof, "JoinedViewReturn", [
        "joined_view_and_writeback", "joined_view_entry_is_inhabited",
    ], batch=batch)


def _correlated_view_return(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = b"""module CorrelatedViewReturn;

public record ByteView<region 'owner>(in<'owner> Span<byte> Bytes);

public ByteView<'owner> PatchOther<region 'owner>(ref<'owner> Span<byte> values, bool first)
    ~> writes(values)
    requires values.CanRead && values.CanWrite
    requires values.Length == 4usize
{
    let selected = if (first) values.Slice(0usize, 1usize).ReadOnly()
                   else values.Slice(1usize, 1usize).ReadOnly();
    if (first) {
        values[1usize] = 8u8;
    } else {
        values[0usize] = 9u8;
    }
    return ByteView(in selected);
}
"""
    with parser.cached_build(TOOLS.parent) as compiled:
        gallina = elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina
        for invalid in (
            source.replace(b"values[1usize] = 8u8;", b"values[0usize] = 8u8;"),
            source.replace(b"values[0usize] = 9u8;", b"values[1usize] = 9u8;"),
            source.replace(b"bool first)", b"bool first, bool patchFirst)").replace(b"    if (first)", b"    if (patchFirst)"),
        ):
            tree = parser.parse_source(compiled, invalid, surface=True)
            with raises(HoldFastError, msg="an overlapping branch write invalidated the selected view") as failure:
                elaborate(invalid, tree)
            error = failure.exception
            return_line = next(n for n, line in enumerate(invalid.splitlines(), 1) if b"return ByteView" in line)
            ensure(error.kind == "type" and error.line == return_line
                   and "cannot prove returned slice is disjoint from an update to 'values'" in error.message,
                   f"wrong refusal for an overlapping returned view: {error}")

    [client] = re.findall(r"^Definition (holdfast_d\d+_PatchOther) :", gallina, re.MULTILINE)
    [projection] = re.findall(r"^Definition (holdfast_d\d+_ByteView_Bytes) :", gallina, re.MULTILINE)
    proof = rf"""
Import HoldFast_CorrelatedViewReturn.
Local Definition trial_index (n : nat) := holdfast_mk_int 4 (holdfast_nat_to_bits 64 n).
Local Definition trial_byte (n : nat) := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Local Definition trial_read := holdfast_Span_Read (holdfast_int 0).
Local Definition view_index (first : bool) := trial_index (if first then 0 else 1).
Local Definition write_index (first : bool) := trial_index (if first then 1 else 0).
Local Definition write_byte (first : bool) := trial_byte (if first then 8 else 9).

Theorem correlated_view_and_writeback : forall values first,
  let view := {projection} ({client} values first) in
  let post := {client}_post_values values first in
  holdfast_Span_Base _ view = holdfast_int_add 4 (holdfast_Span_Base _ post) (view_index first) /\
  holdfast_Span_Length _ view = trial_index 1 /\
  trial_read view (trial_index 0) = trial_read post (view_index first) /\
  trial_read post (write_index first) = write_byte first /\
  (forall k, holdfast_int_ne 4 (write_index first) k = true -> trial_read post k = trial_read values k).
Proof.
  intros values [];
    unfold {client}, {client}_post_values, {projection}, view_index, write_index, write_byte;
    cbv beta iota zeta.
  all: split; [reflexivity |]; split; [reflexivity |]; split.
  1,3: match goal with
       | |- _ = ?post_read =>
         lazymatch post_read with
         | trial_read _ ?index => change (trial_read values index = post_read)
         end
       end; symmetry; apply holdfast_Span_Read_write_other_ne; reflexivity.
  all: split; [apply holdfast_Span_Read_write_same | intros k outside; now apply holdfast_Span_Read_write_other_ne].
Qed.

Local Definition initial_span :=
  holdfast_Span_Write _
    (holdfast_Span_Write _ (holdfast_mk_span (holdfast_int 0) (trial_index 11)
      (trial_index 4) true true true holdfast_bs_empty) (trial_index 0) (trial_byte 3))
    (trial_index 1) (trial_byte 4).
Example correlated_view_observations :
  holdfast_Span_CanRead _ initial_span = true /\
  holdfast_Span_CanWrite _ initial_span = true /\
  holdfast_Span_Length _ initial_span = trial_index 4 /\
  trial_read ({projection} ({client} initial_span true)) (trial_index 0) = trial_byte 3 /\
  trial_read ({projection} ({client} initial_span false)) (trial_index 0) = trial_byte 4 /\
  trial_read ({client}_post_values initial_span true) (trial_index 1) = trial_byte 8 /\
  trial_read ({client}_post_values initial_span false) (trial_index 0) = trial_byte 9.
Proof. repeat split; reflexivity. Qed.
"""
    _replay_view_proof(gallina, proof, "CorrelatedViewReturn", [
        "correlated_view_and_writeback", "correlated_view_observations",
    ], batch=batch)


def _loop_view_return(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = (TOOLS / "tests" / "fixtures" / "loop-view-return.hf").read_bytes()
    loop_start = source.index(b"        foreach")
    loop_end = source.index(b"        return Ok", loop_start)
    with parser.cached_build(TOOLS.parent) as compiled:
        gallina = elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina
        empty = source[:loop_start] + b"        values.Fill(3usize, n, 9u8);\n" + source[loop_end:]
        empty = empty.replace(b"n <= 3usize", b"n == 0usize")
        after_view = source[:loop_start] + b"        values.Fill(1usize, 3usize, 9u8);\n" + source[loop_end:]
        after_view = after_view.replace(b"3usize, 1usize", b"0usize, 1usize")
        for valid in (empty, after_view):
            elaborate(valid, parser.parse_source(compiled, valid, surface=True))
        for invalid in (
            source.replace(b"n <= 3usize", b"n <= 4usize"),
            source.replace(b"3usize, 1usize", b"2usize, 2usize"),
            after_view.replace(b"1usize, 3usize, 9u8", b"0usize, 3usize, 9u8"),
        ):
            parsed = parser.parse_source(compiled, invalid, surface=True)
            with raises(HoldFastError, msg="a fill overlapped the returned view") as failure:
                elaborate(invalid, parsed)
            error = failure.exception
            return_line = next(number for number, line in enumerate(invalid.splitlines(), 1) if b"return Ok" in line)
            ensure(error.kind == "type" and error.line == return_line
                   and "cannot prove returned slice is disjoint from an update to 'values'" in error.message,
                   f"wrong refusal for an overlapping fill: {error}")

    [client] = re.findall(r"^Definition (holdfast_d\d+_InspectAndFill) :", gallina, re.MULTILINE)
    [projection] = re.findall(r"^Definition (holdfast_d\d+_ByteView_Bytes) :", gallina, re.MULTILINE)
    proof = rf"""
Import HoldFast_LoopViewReturn.
Local Definition trial_index (n : nat) := holdfast_mk_int 4 (holdfast_nat_to_bits 64 n).
Local Definition trial_byte (n : nat) := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Local Definition trial_read := holdfast_Span_Read (holdfast_int 0).
Local Definition observed_byte values n :=
  match {client} values n with
  | inr loan => Some (trial_read ({projection} loan) (trial_index 0))
  | inl _ => None
  end.
Local Definition valid_count n := holdfast_int_le 4 n (trial_index 3).
Local Definition expected_byte values n k :=
  if holdfast_int_lt 4 k n then trial_byte 9 else trial_read values k.

Theorem loop_view_and_writeback : forall values n,
  (valid_count n = true ->
    observed_byte values n = Some (trial_read values (trial_index 3)) /\
    observed_byte values n = Some (trial_read ({client}_post_values values n) (trial_index 3)) /\
    (forall k, trial_read ({client}_post_values values n) k = expected_byte values n k)) /\
  (valid_count n = false -> observed_byte values n = None /\ {client}_post_values values n = values).
Proof.
  intros values n. unfold observed_byte, {client}, {client}_post_values. cbv beta.
  match goal with
  | |- context [if ?guard then _ else _] => destruct guard eqn:decision
  end.
  all: match type of decision with
       | _ = ?outcome => change (valid_count n = outcome) in decision
       end; rewrite decision.
  - split; [|discriminate]. intros _. split; [reflexivity|]. split.
    + change (Some (trial_read values (trial_index 3)) =
        Some (trial_read (holdfast_Span_Fill _ values holdfast_usize_zero n (trial_byte 9)) (trial_index 3))).
      symmetry. apply (f_equal (@Some _)).
      apply (holdfast_store_lookup_fill_ge _ _ (trial_index 3)); [exact decision|reflexivity].
    + intros k. unfold expected_byte.
      change ((if holdfast_in_extent k holdfast_usize_zero n then trial_byte 9 else trial_read values k) =
        if holdfast_int_lt 4 k n then trial_byte 9 else trial_read values k).
      unfold holdfast_in_extent. now rewrite holdfast_usize_zero_le.
  - split; [discriminate|intros _; split; reflexivity].
Qed.

Local Definition trial_span :=
  holdfast_Span_Write _ (holdfast_mk_span (holdfast_int 0) (trial_index 11)
    (trial_index 4) true true true holdfast_bs_empty) (trial_index 3) (trial_byte 42).
Example loop_view_entry_is_inhabited :
  holdfast_Span_CanRead _ trial_span = true /\
  holdfast_Span_CanWrite _ trial_span = true /\
  holdfast_Span_Length _ trial_span = trial_index 4 /\
  observed_byte trial_span (trial_index 0) = Some (trial_byte 42) /\
  observed_byte trial_span (trial_index 3) = Some (trial_byte 42) /\
  observed_byte trial_span (trial_index 4) = None.
Proof. repeat split; reflexivity. Qed.
"""
    _replay_view_proof(gallina, proof, "LoopViewReturn", [
        "loop_view_and_writeback", "loop_view_entry_is_inhabited",
    ], batch=batch)


def _lending_span_iteration(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = (TOOLS / "tests" / "fixtures" / "lending-span-iteration.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        gallina = elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina
        bounded = source.replace(b"    requires values.CanRead",
                                 b"    requires values.Length == 4usize\n    requires values.CanRead")
        aliased = bounded.replace(b"    var visits", b"    let savedView = values.ReadOnly();\n    var visits")
        owner_reused = bounded.replace(b"public Nat ", b"public byte ").replace(b"return visits;", b"return values[0usize];")
        view = b"values.Slice(0usize, 1usize).ReadOnly()"
        earlier_use = owner_reused.replace(
            b"    var visits",
            b"    var before = 0u8;\n    { let selected = " + view + b"; before = selected[0usize]; }\n    var visits",
        ).replace(b"return values[0usize];", b"return before;")
        for valid in (owner_reused, earlier_use):
            elaborate(valid, parser.parse_source(compiled, valid, surface=True))
        for candidate, marker, message in (
            (bounded, b"let observed = values[0usize];", "cannot access suspended Span owner 'values'"),
            (aliased, b"let observed = savedView[0usize];", "cannot access suspended Span owner 'values'"),
        ):
            invalid = candidate.replace(b"        element =", b"        " + marker + b"\n        element =")
            with raises(HoldFastError, msg="a competing read bypassed the active element loan") as failure:
                elaborate(invalid, parser.parse_source(compiled, invalid, surface=True))
            error = failure.exception
            read_line = next(number for number, line in enumerate(invalid.splitlines(), 1) if marker in line)
            ensure(error.kind == "type" and error.line == read_line and message in error.message,
                   f"wrong refusal for conflicting access during lending: {error}")
        for invalid, message in (
            (source.replace(b" && values.CanWrite", b""), "Span.CanWrite"),
            (source.replace(b"in values) {", b"in values) invariant visits == 0 {"),
             "could not be established on loop inductive step"),
            (source.replace(b"writes(values)", b"none").replace(b"if (element == 0u8) 9u8 else 1u8", b"element"),
             "write"),
            (owner_reused.replace(b"    var visits", b"    let selected = " + view + b";\n    var visits")
             .replace(b"return values[0usize];", b"return selected[0usize];"),
             "cannot establish exclusive iteration of 'values' with retained Span views or aliases (selected)"),
        ):
            with raises(HoldFastError, msg="a loan was lent without a permission or invariant") as failure:
                elaborate(invalid, parser.parse_source(compiled, invalid, surface=True))
            ensure(failure.exception.kind == "type" and message in failure.exception.message,
                   f"wrong refusal for lending iteration: {failure.exception}")

    [client] = re.findall(r"^Definition (holdfast_d\d+_RewriteElements) :", gallina, re.MULTILINE)
    proof = rf"""
From Stdlib Require Import Arith.PeanoNat Lists.List.
Import HoldFast_LendingSpanIteration ListNotations.
Local Definition trial_word := holdfast_int 0.
Local Definition trial_span := holdfast_Span trial_word.
Local Definition trial_index := holdfast_nat_to_usize.
Local Definition trial_byte n := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Local Definition trial_read := holdfast_Span_Read trial_word.
Local Definition trial_length values := holdfast_int_to_nat 4 (holdfast_Span_Length trial_word values).
Local Definition trial_rewrite value :=
  if holdfast_int_eq 0 value (trial_byte 0) then trial_byte 9 else trial_byte 1.
Local Definition trial_step i values :=
  holdfast_Span_Write trial_word values (trial_index i) (trial_rewrite (trial_read values (trial_index i))).
Local Fixpoint trial_prefix values n :=
  match n with
  | O => values
  | S i => trial_step i (trial_prefix values i)
  end.
Local Definition trial_state values n :=
  holdfast_NatFold (trial_span * (nat * unit))
    (fun i state => (trial_step i (fst state), (fst (snd state) + 1, tt))) (values, (0, tt)) n.
Local Lemma trial_state_correct : forall values n,
  trial_state values n = (trial_prefix values n, (n, tt)).
Proof.
  intros values n. induction n as [|n IH]; [reflexivity|].
  change ((trial_step n (fst (trial_state values n)), (fst (snd (trial_state values n)) + 1, tt)) =
          (trial_step n (trial_prefix values n), (S n, tt))).
  rewrite IH. cbn [fst snd]. now rewrite Nat.add_1_r.
Qed.
Theorem lending_iteration_count_and_writeback : forall values,
  {client} values = trial_length values /\
  (forall k, trial_read ({client}_post_values values) k = trial_read (trial_prefix values (trial_length values)) k).
Proof.
  intros values. split.
  - change (fst (snd (trial_state values (trial_length values))) = trial_length values).
    now rewrite trial_state_correct.
  - intros k. change (trial_read (fst (trial_state values (trial_length values))) k =
                       trial_read (trial_prefix values (trial_length values)) k).
    now rewrite trial_state_correct.
Qed.
Local Lemma trial_prefix_frame : forall values n k,
  (forall i, i < n -> holdfast_int_ne 4 (trial_index i) k = true) ->
  trial_read (trial_prefix values n) k = trial_read values k.
Proof.
  intros values n. induction n as [|n IH]; intros k separate; [reflexivity|].
  change (trial_read (trial_step n (trial_prefix values n)) k = trial_read values k).
  unfold trial_step, trial_read. rewrite holdfast_Span_Read_write_other_ne.
  - apply IH. intros i earlier. apply separate. now apply Nat.lt_lt_succ_r.
  - apply separate, Nat.lt_succ_diag_r.
Qed.
Theorem lending_iteration_frame : forall values k,
  (forall i, i < trial_length values -> holdfast_int_ne 4 (trial_index i) k = true) ->
  trial_read ({client}_post_values values) k = trial_read values k.
Proof.
  intros values k separate. rewrite (proj2 (lending_iteration_count_and_writeback values)). now apply trial_prefix_frame.
Qed.
Local Definition trial_values (a b c d n : nat) :=
  let initial := holdfast_mk_span trial_word (trial_index 17) (trial_index n) true true true holdfast_bs_empty in
  let write s i v := holdfast_Span_Write trial_word s (trial_index i) (trial_byte v) in
  write (write (write (write initial 0 a) 1 b) 2 c) 3 d.
Local Definition trial_observe a b c d n :=
  let values := trial_values a b c d n in
  let post := {client}_post_values values in
  ({client} values, map (fun i => holdfast_int_to_nat 0 (trial_read post (trial_index i))) [0; 1; 2; 3]).
Example lending_prefix_observations :
  map (trial_observe 0 2 0 4) [0; 1; 2; 3; 4] =
    [(0, [0; 2; 0; 4]); (1, [9; 2; 0; 4]); (2, [9; 1; 0; 4]); (3, [9; 1; 9; 4]); (4, [9; 1; 9; 1])] /\
  map (trial_observe 1 0 3 0) [0; 1; 2; 3; 4] =
    [(0, [1; 0; 3; 0]); (1, [1; 0; 3; 0]); (2, [1; 9; 3; 0]); (3, [1; 9; 1; 0]); (4, [1; 9; 1; 9])].
Proof. vm_compute. split; reflexivity. Qed.
"""
    _replay_view_proof(gallina, proof, "LendingSpanIteration", [
        "lending_iteration_count_and_writeback", "lending_iteration_frame", "lending_prefix_observations",
    ], batch=batch)


def _lending_span_continue(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = (TOOLS / "tests" / "fixtures" / "lending-span-continue.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
        gallina = elaborate(source, parsed).gallina
        marker = b"let observed = values[0usize];"
        conflicting = source.replace(
            b"    requires values.CanRead", b"    requires values.Length == 4usize\n    requires values.CanRead",
        ).replace(b"            element = 9u8;", b"            " + marker + b"\n            element = 9u8;")
        with raises(HoldFastError, msg="competing read before continue bypassed the exclusive element loan") as failure:
            elaborate(conflicting, parser.parse_source(compiled, conflicting, surface=True))
        error = failure.exception
        read_line = next(number for number, line in enumerate(conflicting.splitlines(), 1) if marker in line)
        ensure(error.kind == "type" and error.line == read_line
               and "cannot access suspended Span owner 'values'" in error.message,
               f"wrong refusal for the competing access: {error}")

    lowered = loans.lower_function(parsed)
    [grant] = [node.event.loan for node in lowered.graph.nodes if isinstance(node.event, loans.Borrow)]
    writes = [node.name for node in lowered.graph.nodes
              if node.event == loans.Access(grant.place, "write", via=grant.name)]
    report = loans.analyze(lowered.owners, lowered.graph)
    ensure(len(writes) == 2 and {end for path in report.paths for end in path.restorations} == {
        loans.Restoration(node, grant.name, grant.parent, grant.place) for node in writes
    } and all(not path.issues and not path.retained_loans for path in report.paths),
        "both element writes must restore before their back edge")

    [client] = re.findall(r"^Definition (holdfast_d\d+_RewriteAndCountNonzero) :", gallina, re.MULTILINE)
    proof = rf"""
From Stdlib Require Import Arith.PeanoNat Lists.List.
Import HoldFast_LendingSpanContinue ListNotations.
Local Definition trial_word := holdfast_int 0.
Local Definition trial_span := holdfast_Span trial_word.
Local Definition trial_index := holdfast_nat_to_usize.
Local Definition trial_byte n := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Local Definition trial_read := holdfast_Span_Read trial_word.
Local Definition trial_length values := holdfast_int_to_nat 4 (holdfast_Span_Length trial_word values).
Local Definition trial_step i (state : trial_span * (nat * unit)) :=
  let index := trial_index i in
  let zero := holdfast_int_eq 0 (trial_read (fst state) index) (trial_byte 0) in
  (holdfast_Span_Write trial_word (fst state) index (if zero then trial_byte 9 else trial_byte 1),
   (if zero then fst (snd state) else fst (snd state) + 1, tt)).
Local Definition trial_fold values n :=
  holdfast_NatFold (trial_span * (nat * unit)) trial_step (values, (0, tt)) n.
Local Lemma trial_fold_frame : forall values n k,
  (forall i, i < n -> holdfast_int_ne 4 (trial_index i) k = true) ->
  trial_read (fst (trial_fold values n)) k = trial_read values k.
Proof.
  intros values n. induction n as [|n IH]; intros k separate; [reflexivity|].
  change (trial_read (fst (trial_step n (trial_fold values n))) k = trial_read values k).
  unfold trial_step, trial_read. cbn [fst]. rewrite holdfast_Span_Read_write_other_ne.
  - apply IH. intros i earlier. apply separate. now apply Nat.lt_lt_succ_r.
  - apply separate, Nat.lt_succ_diag_r.
Qed.
Theorem lending_continue_frame : forall values k,
  (forall i, i < trial_length values -> holdfast_int_ne 4 (trial_index i) k = true) ->
  trial_read ({client}_post_values values) k = trial_read values k.
Proof.
  intros values k separate.
  change (trial_read (fst (trial_fold values (trial_length values))) k = trial_read values k).
  now apply trial_fold_frame.
Qed.
Local Definition trial_observe (n : nat) (bytes : list nat) :=
  let initial := holdfast_mk_span trial_word (trial_index 17) (trial_index n) true true true holdfast_bs_empty in
  let seed := fun i values => holdfast_Span_Write trial_word values (trial_index i)
                                            (trial_byte (nth i bytes 0)) in
  let values := fold_left (fun s i => seed i s) [0; 1; 2; 3] initial in
  let post := {client}_post_values values in
  ({client} values, map (fun i => holdfast_int_to_nat 0 (trial_read post (trial_index i))) [0; 1; 2; 3]).
Example lending_continue_observations :
  map (fun n => trial_observe n [0; 2; 0; 4]) [0; 1; 2; 3; 4] =
    [(0, [0; 2; 0; 4]); (0, [9; 2; 0; 4]); (1, [9; 1; 0; 4]); (1, [9; 1; 9; 4]); (2, [9; 1; 9; 1])] /\
  trial_observe 4 [1; 0; 3; 0] = (2, [1; 9; 1; 9]).
Proof. vm_compute. split; reflexivity. Qed.
"""
    _replay_view_proof(gallina, proof, "LendingSpanContinue", [
        "lending_continue_frame", "lending_continue_observations",
    ], batch=batch)


def _lending_span_break(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = (TOOLS / "tests" / "fixtures" / "lending-span-break.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
        gallina = elaborate(source, parsed).gallina
        bounded = source.replace(b"    requires values.CanRead",
                                 b"    requires values.Length == 4usize\n    requires values.CanRead")
        aliased = bounded.replace(b"    var visits", b"    let savedView = values.ReadOnly();\n    var visits")
        owner_reused = bounded.replace(b"public Nat ", b"public byte ").replace(b"return visits;", b"return values[0usize];")
        view = b"values.Slice(0usize, 1usize).ReadOnly()"
        elaborate(owner_reused, parser.parse_source(compiled, owner_reused, surface=True))
        for candidate, marker, message in (
            (bounded, b"let observed = values[0usize];", "cannot access suspended Span owner 'values'"),
            (aliased, b"let observed = savedView[0usize];", "cannot access suspended Span owner 'values'"),
        ):
            invalid = candidate.replace(b"        let stop", b"        " + marker + b"\n        let stop")
            with raises(HoldFastError, msg="a competing read bypassed the active element loan") as failure:
                elaborate(invalid, parser.parse_source(compiled, invalid, surface=True))
            error = failure.exception
            read_line = next(number for number, line in enumerate(invalid.splitlines(), 1) if marker in line)
            ensure(error.kind == "type" and error.line == read_line and message in error.message,
                   f"wrong refusal for conflicting access during breaking lending: {error}")
        for invalid, expected_kind, message in (
            (source.replace(b"in values) {", b"in values) invariant visits == 0 {"),
             "type", "could not be established on loop break"),
            (source.replace(b"        if (stop) {\n            break;\n        }",
                            b"        if (stop) {\n            break;\n        } else {\n            visits += 0;\n        }\n        visits += 0;"),
             "unsupported", "a conditional loop exit needs an explicit control-flow result"),
            (owner_reused.replace(b"    var visits", b"    let selected = " + view + b";\n    var visits")
             .replace(b"return values[0usize];", b"return selected[0usize];"),
             "type", "cannot establish exclusive iteration of 'values' with retained Span views or aliases (selected)"),
        ):
            with raises(HoldFastError, msg="invalid break or retained view was accepted") as failure:
                elaborate(invalid, parser.parse_source(compiled, invalid, surface=True))
            ensure(failure.exception.kind == expected_kind and message in failure.exception.message,
                   f"wrong refusal for lending break: {failure.exception}")

    [client] = re.findall(r"^Definition (holdfast_d\d+_RewriteThroughZero) :", gallina, re.MULTILINE)
    proof = rf"""
From Stdlib Require Import Arith.PeanoNat Lists.List.
Import HoldFast_LendingSpanBreak ListNotations.
Local Definition trial_word := holdfast_int 0.
Local Definition trial_span := holdfast_Span trial_word.
Local Definition trial_index := holdfast_nat_to_usize.
Local Definition trial_byte n := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Local Definition trial_read := holdfast_Span_Read trial_word.
Local Definition trial_length values := holdfast_int_to_nat 4 (holdfast_Span_Length trial_word values).
Local Definition trial_step i (state : trial_span * (nat * bool)) :=
  if snd (snd state) then state
  else
    (holdfast_Span_Write trial_word (fst state) (trial_index i) (trial_byte 9),
     (fst (snd state) + 1, holdfast_int_eq 0 (trial_read (fst state) (trial_index i)) (trial_byte 0))).
Local Fixpoint trial_prefix values n :=
  match n with
  | O => (values, (0, false))
  | S i => trial_step i (trial_prefix values i)
  end.
Local Definition trial_state values n :=
  holdfast_NatFold (trial_span * (nat * bool)) trial_step (values, (0, false)) n.
Local Lemma trial_state_correct : forall values n,
  trial_state values n = trial_prefix values n.
Proof.
  intros values n. induction n as [|n IH]; [reflexivity|].
  change (trial_step n (trial_state values n) = trial_step n (trial_prefix values n)).
  now rewrite IH.
Qed.
Theorem lending_break_count_and_writeback : forall values,
  {client} values = fst (snd (trial_prefix values (trial_length values))) /\
  (forall k, trial_read ({client}_post_values values) k = trial_read (fst (trial_prefix values (trial_length values))) k).
Proof.
  intros values. split.
  - change (fst (snd (trial_state values (trial_length values))) =
            fst (snd (trial_prefix values (trial_length values)))).
    now rewrite trial_state_correct.
  - intros k. change (trial_read (fst (trial_state values (trial_length values))) k =
                       trial_read (fst (trial_prefix values (trial_length values))) k).
    now rewrite trial_state_correct.
Qed.
Local Lemma trial_prefix_frozen : forall values i d,
  snd (snd (trial_prefix values i)) = true ->
  trial_prefix values (i + d) = trial_prefix values i.
Proof.
  intros values i d stopped. induction d as [|d IH]; [now rewrite Nat.add_0_r|].
  rewrite Nat.add_succ_r.
  change (trial_step (i + d) (trial_prefix values (i + d)) = trial_prefix values i).
  rewrite IH. unfold trial_step. now rewrite stopped.
Qed.
Local Lemma trial_prefix_frame : forall values n k,
  (forall i, i < n -> holdfast_int_ne 4 (trial_index i) k = true) ->
  trial_read (fst (trial_prefix values n)) k = trial_read values k.
Proof.
  intros values n. induction n as [|n IH]; intros k separate; [reflexivity|].
  change (trial_read (fst (trial_step n (trial_prefix values n))) k = trial_read values k).
  unfold trial_step. destruct (snd (snd (trial_prefix values n))); cbn [fst].
  - apply IH. intros i earlier. apply separate. now apply Nat.lt_lt_succ_r.
  - unfold trial_read. rewrite holdfast_Span_Read_write_other_ne.
    + apply IH. intros i earlier. apply separate. now apply Nat.lt_lt_succ_r.
    + apply separate, Nat.lt_succ_diag_r.
Qed.
Theorem lending_break_frame_and_freeze : forall values k,
  ((forall i, i < trial_length values -> holdfast_int_ne 4 (trial_index i) k = true) ->
   trial_read ({client}_post_values values) k = trial_read values k) /\
  (forall i d, snd (snd (trial_prefix values i)) = true ->
   trial_prefix values (i + d) = trial_prefix values i).
Proof.
  intros values k. split.
  - intros separate. rewrite (proj2 (lending_break_count_and_writeback values)). now apply trial_prefix_frame.
  - intros i d stopped. now apply trial_prefix_frozen.
Qed.
Local Definition trial_values (a b c d n : nat) :=
  let initial := holdfast_mk_span trial_word (trial_index 17) (trial_index n) true true true holdfast_bs_empty in
  let write s i v := holdfast_Span_Write trial_word s (trial_index i) (trial_byte v) in
  write (write (write (write initial 0 a) 1 b) 2 c) 3 d.
Local Definition trial_observe a b c d n :=
  let values := trial_values a b c d n in
  let post := {client}_post_values values in
  ({client} values, map (fun i => holdfast_int_to_nat 0 (trial_read post (trial_index i))) [0; 1; 2; 3]).
Example lending_break_observations :
  trial_observe 1 2 3 4 0 = (0, [1; 2; 3; 4]) /\
  trial_observe 0 2 3 4 4 = (1, [9; 2; 3; 4]) /\
  trial_observe 1 0 2 3 4 = (2, [9; 9; 2; 3]) /\
  trial_observe 1 2 3 0 4 = (4, [9; 9; 9; 9]) /\
  trial_observe 1 2 3 4 4 = (4, [9; 9; 9; 9]).
Proof. vm_compute. repeat split; reflexivity. Qed.
"""
    _replay_view_proof(gallina, proof, "LendingSpanBreak", [
        "lending_break_count_and_writeback", "lending_break_frame_and_freeze", "lending_break_observations",
    ], batch=batch)
    ast = cast("Node", cast("object", parsed["ast"]))
    [function] = cast("list[Node]", ast["declarations"])
    _replay_lending_source_graph(loans.lower_function(function), batch=batch)


def _lending_span_guarded_break(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = (TOOLS / "tests" / "fixtures" / "lending-span-guarded-break.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
        gallina = elaborate(source, parsed).gallina
        marker = b"let observed = values[0usize];"
        conflicting = source.replace(
            b"    requires values.CanRead", b"    requires values.Length == 4usize\n    requires values.CanRead",
        ).replace(b"            element = 9u8;", b"            " + marker + b"\n            element = 9u8;")
        invalid_invariant = source.replace(b"in values) {", b"in values) invariant visits == 0 {")
        for invalid, message in (
            (conflicting, "cannot access suspended Span owner 'values'"),
            (invalid_invariant, "could not be established on loop inductive step"),
        ):
            with raises(HoldFastError, msg="invalid guarded break reached Gallina emission") as failure:
                elaborate(invalid, parser.parse_source(compiled, invalid, surface=True))
            ensure(failure.exception.kind == "type" and message in failure.exception.message,
                   f"wrong refusal for guarded break: {failure.exception}")
            if invalid == conflicting:
                read_line = next(number for number, line in enumerate(conflicting.splitlines(), 1) if marker in line)
                ensure(failure.exception.line == read_line, "competing read must be located on the breaking path")

    lowered = loans.lower_function(parsed)
    [grant] = [node.event.loan for node in lowered.graph.nodes if isinstance(node.event, loans.Borrow)]
    writes = [node.name for node in lowered.graph.nodes
              if node.event == loans.Access(grant.place, "write", via=grant.name)]
    report = loans.analyze(lowered.owners, lowered.graph)
    ensure(len(writes) == 2 and {end for path in report.paths for end in path.restorations} == {
        loans.Restoration(node, grant.name, grant.parent, grant.place) for node in writes
    } and all(not path.issues and not path.retained_loans for path in report.paths),
        "both element writes must restore on the break or back edge")

    [client] = re.findall(r"^Definition (holdfast_d\d+_RewriteUntilZero) :", gallina, re.MULTILINE)
    proof = rf"""
From Stdlib Require Import Arith.PeanoNat Lists.List.
Import HoldFast_LendingSpanGuardedBreak ListNotations.
Local Definition trial_word := holdfast_int 0.
Local Definition trial_span := holdfast_Span trial_word.
Local Definition trial_index := holdfast_nat_to_usize.
Local Definition trial_byte n := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Local Definition trial_read := holdfast_Span_Read trial_word.
Local Definition trial_length values := holdfast_int_to_nat 4 (holdfast_Span_Length trial_word values).
Local Definition trial_write := holdfast_Span_Write trial_word.
Local Definition trial_step i (state : trial_span * (nat * bool)) :=
  if snd (snd state) then state
  else
    let index := trial_index i in
    let zero := holdfast_int_eq 0 (trial_read (fst state) index) (trial_byte 0) in
    (trial_write (fst state) index (if zero then trial_byte 9 else trial_byte 1),
     (if zero then fst (snd state) else fst (snd state) + 1, zero)).
Local Definition trial_fold values n :=
  holdfast_NatFold (trial_span * (nat * bool)) trial_step (values, (0, false)) n.
Local Lemma trial_fold_frame : forall values n k,
  (forall i, i < n -> holdfast_int_ne 4 (trial_index i) k = true) ->
  trial_read (fst (trial_fold values n)) k = trial_read values k.
Proof.
  intros values n. induction n as [|n IH]; intros k separate; [reflexivity|].
  change (trial_read (fst (trial_step n (trial_fold values n))) k = trial_read values k).
  unfold trial_step. destruct (snd (snd (trial_fold values n))); cbn [fst].
  - apply IH. intros i earlier. apply separate. now apply Nat.lt_lt_succ_r.
  - unfold trial_read, trial_write. rewrite holdfast_Span_Read_write_other_ne.
    + apply IH. intros i earlier. apply separate. now apply Nat.lt_lt_succ_r.
    + apply separate, Nat.lt_succ_diag_r.
Qed.
Theorem guarded_break_frame : forall values k,
  (forall i, i < trial_length values -> holdfast_int_ne 4 (trial_index i) k = true) ->
  trial_read ({client}_post_values values) k = trial_read values k.
Proof.
  intros values k separate.
  change (trial_read (fst (trial_fold values (trial_length values))) k = trial_read values k).
  now apply trial_fold_frame.
Qed.
Local Definition trial_observe (n : nat) (bytes : list nat) :=
  let initial := holdfast_mk_span trial_word (trial_index 17) (trial_index n) true true true holdfast_bs_empty in
  let seed := fun i values => trial_write values (trial_index i) (trial_byte (nth i bytes 0)) in
  let values := fold_left (fun s i => seed i s) [0; 1; 2; 3] initial in
  let post := {client}_post_values values in
  ({client} values, map (fun i => holdfast_int_to_nat 0 (trial_read post (trial_index i))) [0; 1; 2; 3]).
Example guarded_break_observations :
  map (fun n => trial_observe n [2; 0; 3; 4]) [0; 1; 2; 3; 4] =
    [(0, [2; 0; 3; 4]); (1, [1; 0; 3; 4]); (1, [1; 9; 3; 4]); (1, [1; 9; 3; 4]); (1, [1; 9; 3; 4])] /\
  trial_observe 4 [0; 2; 3; 4] = (0, [9; 2; 3; 4]) /\
  trial_observe 4 [2; 3; 4; 5] = (4, [1; 1; 1; 1]).
Proof. vm_compute. repeat split; reflexivity. Qed.
"""
    _replay_view_proof(gallina, proof, "LendingSpanGuardedBreak", [
        "guarded_break_frame", "guarded_break_observations",
    ], batch=batch)


def _lending_span_mixed_exits(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = (TOOLS / "tests" / "fixtures" / "lending-span-mixed-exits.hf").read_bytes()
    paired_exits = source.replace(
        b"        }\n        element = 1u8;\n        visits += 1;",
        b"        } else {\n            element = 1u8;\n            visits += 1;\n            continue;\n        }",
    )
    ensure(paired_exits != source, "expected the mixed exit fixture's final fallthrough")
    with parser.cached_build(TOOLS.parent) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
        gallina = elaborate(source, parsed).gallina
        paired_parsed = parser.parse_source(compiled, paired_exits, surface=True)
        paired_gallina = elaborate(paired_exits, paired_parsed).gallina
        marker = b"let observed = values[0usize];"
        conflicting = source.replace(
            b"    requires values.CanRead", b"    requires values.Length == 4usize\n    requires values.CanRead",
        ).replace(b"            element = 8u8;", b"            " + marker + b"\n            element = 8u8;")
        invalid_invariant = source.replace(b"in values) {", b"in values) invariant visits == 0 {").replace(
            b"            element = 8u8;", b"            element = 8u8;\n            visits = 1;",
        ).replace(b"        visits += 1;\n", b"")
        first_guard = paired_exits.index(b"        if (element == 0u8)")
        paired_guard = paired_exits.index(b"        if (element == 3u8)")
        paired_only = paired_exits[:first_guard] + paired_exits[paired_guard:]
        invalid_continue = paired_only.replace(b"in values) {", b"in values) invariant visits == 0 {")
        with raises(HoldFastError, msg="an owner read reached a live element loan on the later break path") as failure:
            elaborate(conflicting, parser.parse_source(compiled, conflicting, surface=True))
        read_line = next(number for number, line in enumerate(conflicting.splitlines(), 1) if marker in line)
        ensure(failure.exception.kind == "type" and failure.exception.line == read_line
               and "cannot access suspended Span owner 'values'" in failure.exception.message,
               f"wrong location or refusal for a competing owner read: {failure.exception}")
        for invalid, phase in ((invalid_invariant, "break"), (invalid_continue, "inductive step")):
            with raises(HoldFastError, msg=f"the {phase} bypassed its loop invariant") as failure:
                elaborate(invalid, parser.parse_source(compiled, invalid, surface=True))
            ensure(failure.exception.kind == "type"
                   and f"could not be established on loop {phase}" in failure.exception.message,
                   f"wrong refusal for an invalid {phase} invariant: {failure.exception}")

    lowered = loans.lower_function(parsed)
    [grant] = [node.event.loan for node in lowered.graph.nodes if isinstance(node.event, loans.Borrow)]
    writes = [node.name for node in lowered.graph.nodes
              if node.event == loans.Access(grant.place, "write", via=grant.name)]
    report = loans.analyze(lowered.owners, lowered.graph)
    ensure(len(writes) == 4 and {end for path in report.paths for end in path.restorations} == {
        loans.Restoration(node, grant.name, grant.parent, grant.place) for node in writes
    } and all(not path.issues and not path.retained_loans for path in report.paths),
        "every last write must restore the element loan before the loop exit or next grant")
    _replay_lending_source_graph(
        loans.lower_function(paired_parsed), normal_writes=(7, 1, 7), early_writes=((9,), (7, 1, 8)), batch=batch,
    )

    [client] = re.findall(r"^Definition (holdfast_d\d+_RewriteMarkedBytes) :", gallina, re.MULTILINE)
    proof = rf"""
From Stdlib Require Import Arith.PeanoNat Lists.List.
Import HoldFast_LendingSpanMixedExits ListNotations.
Local Definition trial_word := holdfast_int 0.
Local Definition trial_span := holdfast_Span trial_word.
Local Definition trial_index := holdfast_nat_to_usize.
Local Definition trial_byte n := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Local Definition trial_read := holdfast_Span_Read trial_word.
Local Definition trial_length values := holdfast_int_to_nat 4 (holdfast_Span_Length trial_word values).
Local Definition trial_write := holdfast_Span_Write trial_word.
Local Definition trial_step i (state : trial_span * (nat * bool)) :=
  if snd (snd state) then state
  else
    let index := trial_index i in
    let is_byte n := holdfast_int_eq 0 (trial_read (fst state) index) (trial_byte n) in
    let replacement :=
      if is_byte 0 then trial_byte 9 else if is_byte 2 then trial_byte 7
      else if is_byte 3 then trial_byte 8 else trial_byte 1 in
    let visits := fst (snd state) in
    let count := if is_byte 0 then visits else if is_byte 2 then visits else if is_byte 3 then visits else visits + 1 in
    let stop := if is_byte 0 then true else if is_byte 2 then false else is_byte 3 in
    (trial_write (fst state) index replacement, (count, stop)).
Local Definition trial_fold values n :=
  holdfast_NatFold (trial_span * (nat * bool)) trial_step (values, (0, false)) n.
Local Lemma trial_fold_frame : forall values n k,
  (forall i, i < n -> holdfast_int_ne 4 (trial_index i) k = true) ->
  trial_read (fst (trial_fold values n)) k = trial_read values k.
Proof.
  intros values n. induction n as [|n IH]; intros k separate; [reflexivity|].
  change (trial_read (fst (trial_step n (trial_fold values n))) k = trial_read values k).
  unfold trial_step. destruct (snd (snd (trial_fold values n))); cbn [fst].
  - apply IH. intros i earlier. apply separate. now apply Nat.lt_lt_succ_r.
  - unfold trial_read, trial_write. rewrite holdfast_Span_Read_write_other_ne.
    + apply IH. intros i earlier. apply separate. now apply Nat.lt_lt_succ_r.
    + apply separate, Nat.lt_succ_diag_r.
Qed.
Theorem mixed_lending_exit_frame : forall values k,
  (forall i, i < trial_length values -> holdfast_int_ne 4 (trial_index i) k = true) ->
  trial_read ({client}_post_values values) k = trial_read values k.
Proof.
  intros values k separate.
  change (trial_read (fst (trial_fold values (trial_length values))) k = trial_read values k).
  now apply trial_fold_frame.
Qed.
Local Definition trial_observe (n : nat) (bytes : list nat) :=
  let initial := holdfast_mk_span trial_word (trial_index 17) (trial_index n) true true true holdfast_bs_empty in
  let positions := [0; 1; 2; 3; 4] in
  let values := fold_left (fun s i => trial_write s (trial_index i) (trial_byte (nth i bytes 0))) positions initial in
  let post := {client}_post_values values in
  ({client} values, map (fun i => holdfast_int_to_nat 0 (trial_read post (trial_index i))) positions).
Example mixed_lending_exit_observations :
  map (fun n => trial_observe n [2; 4; 3; 0; 80]) [0; 1; 2; 3; 4; 5] =
    [(0, [2; 4; 3; 0; 80]); (0, [7; 4; 3; 0; 80]); (1, [7; 1; 3; 0; 80]);
     (1, [7; 1; 8; 0; 80]); (1, [7; 1; 8; 0; 80]); (1, [7; 1; 8; 0; 80])] /\
  trial_observe 5 [4; 0; 2; 3; 8] = (1, [1; 9; 2; 3; 8]) /\
  trial_observe 4 [5; 2; 6; 2; 8] = (2, [1; 7; 1; 7; 8]).
Proof. vm_compute. repeat split; reflexivity. Qed.
"""
    for emitted in (gallina, paired_gallina):
        _replay_view_proof(emitted, proof, "LendingSpanMixedExits", [
            "mixed_lending_exit_frame", "mixed_lending_exit_observations",
        ], batch=batch)


def _replay_lending_source_graph(
    lowered: loans.LoweredFunction, *, normal_writes: tuple[int, ...] = (9, 9),
    early_writes: tuple[tuple[int, ...], ...] = ((9,),),
    batch: rocq_cache.BatchChecker | None = None,
) -> None:
    """Replay the fixture's scoped loan on a fixed abstract element and frame."""
    graph = lowered.graph
    nodes = {node.name: node for node in graph.nodes}
    [(grant, loan)] = [(node, node.event.loan) for node in graph.nodes if isinstance(node.event, loans.Borrow)]
    ensure(loan.mode == "exclusive" and loan.scoped and loan.place == loans.Place(loan.parent, ("*",)),
           f"expected a scoped exclusive owner element, got {loan}")
    reads = [node for node in graph.nodes if node.event == loans.Use(loan.name)]
    writes = {}
    for node in graph.nodes:
        if node.event == loans.Access(loan.place, "write", loan.name):
            literal = cast("Node", lowered.node_sites[node.name]["value"])
            ensure(literal["kind"] == "nat" and literal["suffix"] == "u8", "expected a literal byte write")
            value = int(cast("str", literal["value"]))
            ensure(value not in writes, f"ambiguous literal write {value}")
            writes[value] = node
    report = loans.analyze(lowered.owners, graph)
    ensure(all(not path.issues and not path.retained_loans for path in report.paths),
           f"the source graph had unresolved loan conflicts or retained loans: {report}")
    ends = {end for path in report.paths for end in path.restorations}
    ensure(ends == {loans.Restoration(write.name, loan.name, loan.parent, loan.place) for write in writes.values()},
           f"expected restoration after every path's last element write, got {ends}")

    [header] = [node for node in graph.nodes if grant.name in node.successors]
    [loop_exit] = [name for name in header.successors if name != grant.name]
    [terminal] = [node.name for node in graph.nodes if not node.successors]
    ensure(nodes[terminal].event == loans.Return("return"), "expected the fixture's scalar return")

    def source_path(start: str, finish: str, blocked: set[str]) -> list[str]:
        pending = [[start]]
        paths = []
        while pending:
            path = pending.pop()
            if path[-1] == finish:
                paths.append(path)
                continue
            pending.extend([*path, name] for name in nodes[path[-1]].successors if name not in path and name not in blocked)
        ensure(len(paths) == 1, f"expected one source path from {start} to {finish}, got {paths}")
        [path] = paths
        return path

    def trace(values: tuple[int, ...], breaks: bool) -> list[str]:
        path = source_path(graph.entry, header.name, set())
        all_writes = {write.name for write in writes.values()}
        for i, value in enumerate(values):
            write = writes[value].name
            blocked = all_writes - {write}
            end = loop_exit if breaks and i == len(values) - 1 else header.name
            path.extend(source_path(header.name, write, blocked | {loop_exit})[1:])
            path.extend(source_path(write, end, blocked | ({header.name, loop_exit} - {end}))[1:])
        path.extend(source_path(path[-1], terminal, {grant.name})[1:])
        return path

    points = {node.name: index for index, node in enumerate(graph.nodes)}
    restoration_points = {write.name: index for index, write in enumerate(writes.values(), len(points))}
    operations = {
        grant.name: "IStep (OpBorrow 1 1 None trial_element LExclusive)",
        **{read.name: "IStep (OpRead trial_element (Some 1))" for read in reads},
        **{write.name: f"write_element {points[write.name]} {value}" for value, write in writes.items()},
    }

    def nats(values: list[int]) -> str:
        return "; ".join(str(value) for value in values)

    entries: list[str] = []
    for node in graph.nodes:
        event = node.event
        if node.name not in operations:
            ensure(isinstance(event, (loans.Nop, loans.Drop, loans.InvalidateSymbol, loans.Return))
                   or (isinstance(event, loans.Access) and event.via is None and not event.place.fields
                       and (event.place.owner != loan.parent or event.kind == "read")),
                   f"unmodeled resource operation at {node.name}: {event}")
        if node.name in restoration_points:
            restore_point = restoration_points[node.name]
            successors = [restore_point]
            following = nats([points[n] for n in node.successors])
            entries.append(f"trial_node {restore_point} (restore {restore_point}) [{following}]")
        else:
            successors = [points[n] for n in node.successors]
        instruction = operations.get(node.name, "INop")
        entries.append(f"trial_node {points[node.name]} ({instruction}) [{nats(successors)}]")

    def successors(path: list[str]) -> str:
        result: list[int] = []
        for name in path[1:]:
            result.append(points[name])
            if name in restoration_points:
                result.append(restoration_points[name])
        return nats(result)

    empty = successors(trace((), False))
    normal = successors(trace(normal_writes, False))
    early = [(values[-1], successors(trace(values, True))) for values in early_writes]
    # Carry the loan through intervening guard and dispatch nodes, up to
    # each write's synthetic restoration. Skipping these points would
    # disconnect the write from its issuing event.
    pending = [grant.name]
    active: set[str] = set()
    while pending:
        name = pending.pop()
        if name in active:
            continue
        active.add(name)
        if name not in restoration_points:
            pending.extend(nodes[name].successors)
    ensure(operations.keys() <= active, "an access is unreachable during the loan")
    checked = sorted(points[name] for name in active)
    live = "; ".join(f"({point}, 1)" for point in checked)
    contains = "; ".join(f"({point}, 1, 1)" for point in checked)
    kills = "; ".join(f"({point}, 1)" for point in restoration_points.values())
    conjunction = " /\\\n  "
    early_observations = conjunction.join(
        f"observe (check_scoped_loan_exit (trial_input 0) trial_closed [{path}] [1]) = Some (Some {value}, Some 42)"
        for value, path in early
    )
    missing_back_edge_ends = conjunction.join(
        f"exec_cfg_path (trial_input 4) (trial_open {restoration_points[writes[value].name]}) "
        f"(cfg_entry trial_closed) [{normal}] = None"
        for value in dict.fromkeys(normal_writes[:-1])
    )
    missing_exit_ends = conjunction.join(
        f"(let open_cfg := trial_open {restoration_points[writes[value].name]} in\n"
        f"   observe (exec_cfg_path (trial_input 0) open_cfg (cfg_entry open_cfg) [{path}]) = Some (Some {value}, Some 42) /\\\n"
        f"   check_scoped_loan_exit (trial_input 0) open_cfg [{path}] [1] = None)"
        for value, path in early
    )
    early_certificates = conjunction.join(
        f"check_loan_certificate (trial_certificate (trial_input 0) trial_closed [{path}]) = true"
        for _, path in early
    )
    conflicting_value, conflicting_path = early[0]
    proof = rf"""
Local Definition trial_element := PElem (PRoot 1) 0.
Local Definition trial_frame := PElem (PRoot 1) 1.
Local Definition trial_node p instr successors :=
  {{| cn_point := p; cn_instr := instr; cn_succs := successors |}}.
Local Definition trial_cfg (write_element : nat -> nat -> cfg_instr) (restore : nat -> cfg_instr) : polonius_cfg :=
  {{| cfg_entry := {points[graph.entry]}; cfg_nodes := [{'; '.join(entries)}]; cfg_exits := [{points[terminal]}];
     cfg_issues := [({points[grant.name]}, 1, 1)]; cfg_subsets := [];
     cfg_live := [{live}]; cfg_kills := [{kills}]; cfg_contains := [{contains}] |}}.
Local Definition trial_state (elements : list owner_val) : machine_state :=
  {{| st_mem := [(1, {{| oe_borrowed := true; oe_val := VContainer 5 2 elements |}})];
     st_loans := []; st_refs := []; st_next_bid := 10 |}}.
Local Definition trial_input first := trial_state [VScalar first; VScalar 42].
Local Definition trial_write (_ : nat) value := IStep (OpStableWrite trial_element (Some 1) value).
Local Definition trial_conflict at_point point value :=
  if Nat.eqb at_point point then IStep (OpStableWrite trial_element None value) else trial_write point value.
Local Definition trial_close (_ : nat) := IStep (OpEndLoan 1).
Local Definition trial_closed := trial_cfg trial_write trial_close.
Local Definition trial_open at_point := trial_cfg trial_write
  (fun point => if Nat.eqb at_point point then INop else trial_close point).
Local Definition observe (result : option (point_id * machine_state)) :=
  match result with
  | Some (_, state) => Some (read_scalar_mem (st_mem state) trial_element,
                              read_scalar_mem (st_mem state) trial_frame)
  | None => None
  end.

Example source_lending_empty :
  check_scoped_loan_exit (trial_state []) trial_closed [{empty}] [1] =
    Some ({points[terminal]}, trial_state []).
Proof. vm_compute. reflexivity. Qed.

Example source_lending_normal_and_early :
  observe (check_scoped_loan_exit (trial_input 4) trial_closed [{normal}] [1]) = Some (Some {normal_writes[-1]}, Some 42) /\
  {early_observations}.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example source_lending_retained_on_back_edge :
  {missing_back_edge_ends}.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example source_lending_retained_on_break :
  {missing_exit_ends}.
Proof. vm_compute. repeat split; reflexivity. Qed.

Local Definition trial_certificate input cfg successors :=
  {{| lc_init_state := input; lc_cfg := cfg; lc_successors := successors;
     lc_observed_loans := [1]; lc_checked_facts := [] |}}.

Example source_lending_certificate_follows_back_edge_and_break :
  check_loan_certificate (trial_certificate (trial_input 4) trial_closed [{normal}]) = true /\
  {early_certificates}.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example source_lending_certificate_requires_connected_exit :
  check_loan_certificate (trial_certificate (trial_input 4) trial_closed (tl [{normal}])) = false /\
  check_loan_certificate (trial_certificate (trial_input 4) trial_closed (removelast [{normal}])) = false.
Proof. vm_compute. split; reflexivity. Qed.

Example source_lending_certificate_checks_the_written_place :
  let conflicting := trial_cfg (trial_conflict {points[writes[conflicting_value].name]}) trial_close in
  check_polonius_closure conflicting = true /\
  forallb (polonius_node_consistent conflicting) (cfg_nodes conflicting) = true /\
  check_loan_certificate (trial_certificate (trial_input 0) conflicting [{conflicting_path}]) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.
"""
    _replay_loan_certificates(proof, "LendingSourceGraph", batch=batch)


def _lending_filter_return(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = (TOOLS / "tests" / "fixtures" / "lending-filter-return.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        gallina = elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina

        # 1. Writing to the returned slice index before early return violates disjointness
        overlapping = source.replace(
            b"            return Ok(ByteView(in selected));",
            b"            buf[i] = 9u8;\n            return Ok(ByteView(in selected));",
        )
        with raises(HoldFastError, msg="overlapping write before returned view") as overlap_err:
            elaborate(overlapping, parser.parse_source(compiled, overlapping, surface=True))
        return_line = next(n for n, line in enumerate(overlapping.splitlines(), 1) if b"return Ok" in line)
        ensure(
            overlap_err.exception.kind == "type"
            and overlap_err.exception.line == return_line
            and "cannot prove returned slice is disjoint from an update to 'buf'" in overlap_err.exception.message,
            f"unexpected error for overlapping early-return write: {overlap_err.exception}",
        )

        # 2. Missing write permission on continue-path update is refused
        no_write = source.replace(b"requires buf.CanRead && buf.CanWrite", b"requires buf.CanRead").replace(
            b"        invariant buf.CanWrite\n", b""
        )
        with raises(HoldFastError, msg="missing Span.CanWrite permission") as perm_err:
            elaborate(no_write, parser.parse_source(compiled, no_write, surface=True))
        ensure(
            perm_err.exception.kind == "type" and "Span.CanWrite" in perm_err.exception.message,
            f"unexpected error for missing write permission: {perm_err.exception}",
        )

        # 3. Returning an out-of-bounds slice from the loop body is refused
        oob_slice = source.replace(
            b"if (buf[i] != 0u8) {", b"if (buf[i] != 0u8 && len < 100usize) {"
        ).replace(b"buf.Slice(i, 1usize)", b"buf.Slice(i, 2usize)")
        with raises(HoldFastError, msg="out-of-bounds loop slice") as bounds_err:
            elaborate(oob_slice, parser.parse_source(compiled, oob_slice, surface=True))
        ensure(
            bounds_err.exception.kind == "type" and "slice" in bounds_err.exception.message.lower(),
            f"unexpected error for out-of-bounds slice: {bounds_err.exception}",
        )

    [client] = re.findall(r"^Definition (holdfast_d\d+_FirstNonZeroAndMark) :", gallina, re.MULTILINE)
    [view_ty] = re.findall(r"^Definition (holdfast_d\d+_ByteView) :", gallina, re.MULTILINE)
    [view_ctor] = re.findall(r"^Definition (holdfast_d\d+_ByteView_ctor) :", gallina, re.MULTILINE)
    [projection] = re.findall(r"^Definition (holdfast_d\d+_ByteView_Bytes) :", gallina, re.MULTILINE)
    proof = rf"""
Import HoldFast_LendingFilterReturn.
Local Definition trial_word := holdfast_int 4.
Local Definition trial_index (n : nat) := holdfast_mk_int 4 (holdfast_nat_to_bits 64 n).
Local Definition trial_byte (n : nat) := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Local Definition trial_span := holdfast_Span (holdfast_int 0).
Local Definition trial_read := holdfast_Span_Read (holdfast_int 0).
Local Definition trial_length s := holdfast_int_to_nat 4 (holdfast_Span_Length (holdfast_int 0) s).
Local Definition trial_res := holdfast_Result {view_ty} bool.
Local Definition trial_state_t := (trial_span * (unit + trial_res))%type.
Local Definition observe_res (r : trial_res) : option (nat * nat) :=
  match r with
  | inl _ => None
  | inr v =>
      Some (holdfast_int_to_nat 0 (trial_read ({projection} v) (trial_index 0)),
            holdfast_int_to_nat 4 (holdfast_Span_Length (holdfast_int 0) ({projection} v)))
  end.
Local Definition trial_step (i : nat) (st : trial_state_t) : trial_state_t :=
  match snd st with
  | inr _ => st
  | inl _ =>
      let cur := fst st in
      let idx := holdfast_nat_to_usize (holdfast_int_to_nat 4 (trial_index 0) + i) in
      if holdfast_int_ne 0 (trial_read cur idx) (trial_byte 0)
      then (cur, inr (inr ({view_ctor} (holdfast_Span_ReadOnly (holdfast_int 0) (holdfast_Span_Slice (holdfast_int 0) cur idx (trial_index 1))))))
      else (holdfast_Span_Write (holdfast_int 0) cur idx (trial_byte 9), inl tt)
  end.
Local Fixpoint trial_prefix buf n : trial_state_t :=
  match n with
  | O => (buf, inl tt)
  | S i => trial_step i (trial_prefix buf i)
  end.
Local Definition trial_state buf n :=
  holdfast_NatFold trial_state_t trial_step (buf, inl tt) n.
Local Lemma trial_state_correct : forall buf n,
  trial_state buf n = trial_prefix buf n.
Proof.
  intros buf n. induction n as [|n IH]; [reflexivity|].
  change (trial_step n (trial_state buf n) = trial_step n (trial_prefix buf n)).
  now rewrite IH.
Qed.
Theorem lending_filter_matches_recursive : forall buf,
  let st := trial_prefix buf (trial_length buf) in
  {client} buf = (match snd st with inl _ => inl false | inr r => r end) /\
  (forall k, trial_read ({client}_post_buf buf) k = trial_read (fst st) k).
Proof.
  intros buf.
  assert (Hsub : trial_length buf - holdfast_int_to_nat 4 (trial_index 0) = trial_length buf) by (destruct (trial_length buf); reflexivity).
  unfold {client}, {client}_post_buf. cbv beta.
  split.
  - change (match snd (trial_state buf (trial_length buf - holdfast_int_to_nat 4 (trial_index 0))) with inl _ => inl false | inr r => r end =
            match snd (trial_prefix buf (trial_length buf)) with inl _ => inl false | inr r => r end).
    rewrite Hsub. now rewrite trial_state_correct.
  - intros k. change (trial_read (fst (trial_state buf (trial_length buf - holdfast_int_to_nat 4 (trial_index 0)))) k =
                      trial_read (fst (trial_prefix buf (trial_length buf))) k).
    rewrite Hsub. now rewrite trial_state_correct.
Qed.
Local Lemma trial_prefix_frozen : forall buf i d r,
  snd (trial_prefix buf i) = inr r ->
  trial_prefix buf (i + d) = trial_prefix buf i.
Proof.
  intros buf i d r hit. induction d as [|d IH]; [rewrite <- plus_n_O; reflexivity|].
  rewrite <- plus_n_Sm.
  change (trial_step (i + d) (trial_prefix buf (i + d)) = trial_prefix buf i).
  rewrite IH. unfold trial_step. now rewrite hit.
Qed.
Local Lemma trial_prefix_frame : forall buf n k,
  (forall i, i < n ->
    holdfast_int_ne 4 (holdfast_nat_to_usize (holdfast_int_to_nat 4 (trial_index 0) + i)) k = true) ->
  trial_read (fst (trial_prefix buf n)) k = trial_read buf k.
Proof.
  intros buf n. induction n as [|n IH]; intros k sep; [reflexivity|].
  assert (earlier : forall i, i < n ->
    holdfast_int_ne 4 (holdfast_nat_to_usize (holdfast_int_to_nat 4 (trial_index 0) + i)) k = true)
    by (intros i hi; apply sep; exact (le_S _ _ hi)).
  change (trial_read (fst (trial_step n (trial_prefix buf n))) k = trial_read buf k).
  unfold trial_step. destruct (snd (trial_prefix buf n)) as [[]|r] eqn:Hst.
  - set (cur := fst (trial_prefix buf n)).
    set (idx := holdfast_nat_to_usize (holdfast_int_to_nat 4 (trial_index 0) + n)).
    destruct (holdfast_int_ne 0 (trial_read cur idx) (trial_byte 0)); cbn [fst].
    + exact (IH k earlier).
    + unfold trial_read. rewrite holdfast_Span_Read_write_other_ne.
      * exact (IH k earlier).
      * apply sep. exact (le_n (S n)).
  - exact (IH k earlier).
Qed.
Theorem lending_filter_frame_and_freeze : forall buf k,
  ((forall i, i < trial_length buf ->
    holdfast_int_ne 4 (holdfast_nat_to_usize (holdfast_int_to_nat 4 (trial_index 0) + i)) k = true) ->
   trial_read ({client}_post_buf buf) k = trial_read buf k) /\
  (forall i d r, snd (trial_prefix buf i) = inr r ->
   trial_prefix buf (i + d) = trial_prefix buf i).
Proof.
  intros buf k. split.
  - intros sep. rewrite (proj2 (lending_filter_matches_recursive buf) k). now apply trial_prefix_frame.
  - intros i d r hit. exact (trial_prefix_frozen buf i d r hit).
Qed.
Local Definition trial_buf (a b c d n : nat) :=
  let initial := holdfast_mk_span (holdfast_int 0) (trial_index 19) (trial_index n) true true true holdfast_bs_empty in
  let write s i v := holdfast_Span_Write (holdfast_int 0) s (trial_index i) (trial_byte v) in
  write (write (write (write initial 0 a) 1 b) 2 c) 3 d.
Local Definition trial_observe a b c d n :=
  let buf := trial_buf a b c d n in
  let res := {client} buf in
  let post := {client}_post_buf buf in
  let rd i := holdfast_int_to_nat 0 (trial_read post (trial_index i)) in
  (observe_res res, (rd 0, rd 1, rd 2, rd 3)).
Example lending_filter_observations :
  trial_observe 5 0 0 0 4 = (Some (5, 1), (5, 0, 0, 0)) /\
  trial_observe 0 0 7 3 4 = (Some (7, 1), (9, 9, 7, 3)) /\
  trial_observe 0 0 0 0 4 = (None, (9, 9, 9, 9)) /\
  trial_observe 1 2 3 4 0 = (None, (1, 2, 3, 4)).
Proof. vm_compute. repeat split; reflexivity. Qed.
"""
    _replay_view_proof(gallina, proof, "LendingFilterReturn", [
        "lending_filter_matches_recursive", "lending_filter_frame_and_freeze", "lending_filter_observations",
    ], batch=batch)


def _lending_range_exits(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = (TOOLS / "tests" / "fixtures" / "lending-range-exits.hf").read_bytes()
    body_start = b"        if (buf[i] != 0u8)"
    body_end = b"        break;\n    }"
    start = source.index(body_start)
    end = source.index(body_end) + len(body_end)
    guarded_source = source[:start] + b"""        if (buf[i] == 0u8)
        {
            buf[i] = 9u8;
            continue;
        }
        if (!accept)
        {
            break;
        }
        assert accept;
        let selected = buf.Slice(i, 1usize).ReadOnly();
        return Ok(ByteView(in selected));
    }""" + source[end:]
    split_guard = b"        if (!accept)\n        {\n            break;\n        }"
    matched_source = guarded_source.replace(
        b"""        if (buf[i] == 0u8)
        {
            buf[i] = 9u8;
            continue;
        }""",
        b"""        match (buf[i] == 0u8)
        {
            true => {
                buf[i] = 9u8;
                continue;
            },
            false => {},
        }""",
    ).replace(
        split_guard,
        b"""        match (accept)
        {
            false => { break; },
            true => {},
        }""",
    )
    returning_guard = guarded_source.replace(
        split_guard, b"""        if (!accept)
        {
            buf[i] = 8u8;
            return Err(false);
        }""",
    )
    write_prefix = b"            let prefix = 45u8;\n            buf[0usize] = prefix;"
    explicit_arms = (
        split_guard + b"\n        else\n        {\n" + write_prefix + b"\n        }",
        b"        if (accept)\n        {\n" + write_prefix + b"\n        }\n        else\n        {\n            break;\n        }",
    )
    nested_exit = b"""            if (buf[i] == 7u8)
            {
                break;
            }
            else
            {
                buf[i] = 8u8;
                return Err(false);
            }"""
    explicit_guards = [
        guarded_source.replace(split_guard, arms).replace(
            b"assert accept;", b"assert accept;\n        assert buf[0usize] == 45u8;",
        )
        for arms in explicit_arms
    ]
    nested_guard = explicit_guards[0].replace(b"            break;", nested_exit)
    nested_guard_without_else = guarded_source.replace(b"            break;", nested_exit)
    scope_declarations = b"""module LendingRangeExits;
public interface IDispose { Unit Dispose(in This value); }
public record PrefixHandle(byte Byte);
public impl PrefixHandle : IDispose { public Unit Dispose(in PrefixHandle value) => (); }
"""
    scoped_guard = explicit_guards[0].replace(b"module LendingRangeExits;", scope_declarations).replace(
        write_prefix,
        b"            using let prefix = PrefixHandle(45u8);\n            buf[0usize] = prefix.Byte;",
    )
    scope = b"using let resource = PrefixHandle(45u8);"
    scoped_loop = guarded_source.replace(b"module LendingRangeExits;", scope_declarations)
    outer_scope = scoped_loop.replace(b"    let len = buf.Length;", b"    " + scope + b"\n    let len = buf.Length;")
    inner_scope = scoped_loop.replace(b"        if (buf[i] == 0u8)", b"        " + scope + b"\n        if (buf[i] == 0u8)")
    with parser.cached_build(TOOLS.parent) as compiled:
        gallina = elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina
        guarded_gallina = elaborate(
            guarded_source, parser.parse_source(compiled, guarded_source, surface=True),
        ).gallina
        matched_gallina = elaborate(
            matched_source, parser.parse_source(compiled, matched_source, surface=True),
        ).gallina
        returning_gallina = elaborate(
            returning_guard, parser.parse_source(compiled, returning_guard, surface=True),
        ).gallina
        explicit_gallina = [
            elaborate(candidate, parser.parse_source(compiled, candidate, surface=True)).gallina
            for candidate in explicit_guards
        ]
        nested_gallina = elaborate(nested_guard, parser.parse_source(compiled, nested_guard, surface=True)).gallina
        nested_implicit_gallina = elaborate(
            nested_guard_without_else, parser.parse_source(compiled, nested_guard_without_else, surface=True),
        ).gallina
        scoped_gallina = elaborate(scoped_guard, parser.parse_source(compiled, scoped_guard, surface=True)).gallina
        outer_gallina = elaborate(outer_scope, parser.parse_source(compiled, outer_scope, surface=True)).gallina
        for control, other in (("break", b"continue;"), ("continue", b"break;")):
            escaping_scope = inner_scope.replace(other, b"return Err(false);")
            with raises(HoldFastError, msg=f"{control} escaped a using scope") as failure:
                elaborate(escaping_scope, parser.parse_source(compiled, escaping_scope, surface=True))
            [(line, column)] = [
                (n, text.index(scope) + 1)
                for n, text in enumerate(escaping_scope.splitlines(), 1) if scope in text
            ]
            error = failure.exception
            ensure(error.kind == "type" and (error.line, error.column) == (line, column)
                   and f"cannot '{control}' out of a 'using' scope without closing 'resource'" in error.message,
                   f"wrong scoped loop exit refusal: {error}")
        unreachable_tail = guarded_source.replace(b"if (!accept)", b"if (true)").replace(
            b"assert accept;\n        let selected = buf.Slice(i, 1usize).ReadOnly();\n        return Ok(ByteView(in selected));",
            b"assert false;\n        return Err(false);",
        )
        elaborate(unreachable_tail, parser.parse_source(compiled, unreachable_tail, surface=True))
        invalid_guards = [
            (candidate.replace(b"assert accept;", b"assert !accept;"), b"assert !accept;")
            for candidate in (
                guarded_source, matched_source, returning_guard, nested_guard, nested_guard_without_else,
                *explicit_guards,
            )
        ]
        invalid_guards.append((
            nested_guard.replace(b"                return Err(false);\n", b""), b"assert accept;",
        ))
        for invalid_guard, assertion in invalid_guards:
            with raises(HoldFastError, msg="the guard's exiting path supplied a fact to its fallthrough") as failure:
                elaborate(invalid_guard, parser.parse_source(compiled, invalid_guard, surface=True))
            [(line, column)] = [
                (n, text.index(assertion) + 1)
                for n, text in enumerate(invalid_guard.splitlines(), 1) if assertion in text
            ]
            error = failure.exception
            ensure(error.kind == "type" and (error.line, error.column) == (line, column)
                   and "assertion could not be established" in error.message, f"wrong guarded path refusal: {error}")
        for candidate in (nested_guard, *explicit_guards):
            invalid_scope = candidate.replace(b"assert accept;", b"assert prefix == 45u8;")
            with raises(HoldFastError, msg="a guard branch's local escaped into the following statements") as failure:
                elaborate(invalid_scope, parser.parse_source(compiled, invalid_scope, surface=True))
            [(line, column)] = [
                (n, text.index(b"prefix == 45u8") + 1)
                for n, text in enumerate(invalid_scope.splitlines(), 1) if b"prefix == 45u8" in text
            ]
            error = failure.exception
            ensure(error.kind == "name" and (error.line, error.column) == (line, column) and "prefix" in error.message,
                   f"wrong guarded branch scope refusal: {error}")
        for anchor, replacement, site, message in (
            (b"return Ok(ByteView(in selected));\n            }",
             b"return Ok(ByteView(in selected));\n            }\n            else\n            {\n"
             b"                buf = buf.Slice(0usize, 0usize);\n                break;\n            }",
             b"invariant buf.Length == len", "could not be established on loop break"),
            (b"buf[i] = 9u8;", b"buf = buf.Slice(0usize, 0usize);",
             b"invariant buf.Length == len", "could not be established on loop inductive step"),
            (b"invariant i <= len", b"invariant i == start",
             b"invariant i == start", "could not be established on loop inductive step"),
            (b"decreases len - i", b"decreases 0usize",
             b"decreases 0usize", "could not be proved to strictly decrease on inductive step"),
            (b"return Ok", b"buf[i] = 8u8;\n                return Ok",
             b"foreach (let i in start .. len)", "cannot prove returned slice is disjoint from an update to 'buf'"),
        ):
            ensure(source.count(anchor) == 1, f"expected one edited range clause or statement {anchor!r}")
            invalid = source.replace(anchor, replacement)
            with raises(HoldFastError, msg=f"invalid returning range accepted after editing {anchor!r}") as failure:
                elaborate(invalid, parser.parse_source(compiled, invalid, surface=True))
            [(line, column)] = [
                (n, text.index(site) + 1) for n, text in enumerate(invalid.splitlines(), 1) if site in text
            ]
            error = failure.exception
            ensure(error.kind == "type" and (error.line, error.column) == (line, column) and message in error.message,
                   f"wrong refusal for the returning range at {error.line}:{error.column}: {error}")

    replays = [
        (gallina, 44, 7, 31), (guarded_gallina, 44, 7, 31), (matched_gallina, 44, 7, 31),
        (returning_gallina, 44, 8, 8),
        (scoped_gallina, 45, 7, 31), (outer_gallina, 44, 7, 31),
        (nested_gallina, 45, 7, 8), (nested_implicit_gallina, 44, 7, 8),
        *((emitted, 45, 7, 31) for emitted in explicit_gallina),
    ]
    for emitted, prefix, break_byte, refused_byte in replays:
        [filter_bytes] = re.findall(r"^Definition (holdfast_d\d+_MarkUntilNonZero) :", emitted, re.MULTILINE)
        [view_bytes] = re.findall(r"^Definition (holdfast_d\d+_ByteView_Bytes) :", emitted, re.MULTILINE)
        proof = rf"""
Import HoldFast_LendingRangeExits.
Local Definition byte := holdfast_int 0.
Local Definition word n := holdfast_mk_int 4 (holdfast_nat_to_bits 64 n).
Local Definition octet n := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Local Definition read s i := holdfast_int_to_nat 0 (holdfast_Span_Read byte s (word i)).
Local Definition buffer a b :=
  let init := holdfast_mk_span byte (word 19) (word 4) true true true holdfast_bs_empty in
  let write s i v := holdfast_Span_Write byte s (word i) (octet v) in
  write (write (write (write (write init 0 44) 1 0) 2 a) 3 b) 4 61.
Local Definition shape s :=
  (holdfast_Span_Base byte s, holdfast_Span_Length byte s, holdfast_Span_Tag byte s,
   holdfast_Span_PermRead byte s, holdfast_Span_PermWrite byte s).
Local Definition observe buf start accept :=
  let view := match {filter_bytes} buf (word start) accept with
              | inl error => inl error
              | inr selected =>
                let bytes := {view_bytes} selected in inr (read bytes 0, shape bytes)
              end in
  let post := {filter_bytes}_post_buf buf (word start) accept in
  (view, (read post 0, read post 1, read post 2, read post 3, read post 4)).
Example lending_range_paths :
  observe (buffer 7 31) 1 true =
    (inr (7, (word 21, word 1, true, true, false)), ({prefix}, 9, 7, 31, 61)) /\
  observe (buffer 7 31) 1 false = (inl false, (44, 9, {break_byte}, 31, 61)) /\
  observe (buffer 31 7) 1 false = (inl false, (44, 9, {refused_byte}, 7, 61)) /\
  observe (buffer 0 0) 1 true = (inl false, (44, 9, 9, 9, 61)) /\
  observe (buffer 7 31) 4 true = (inl false, (44, 0, 7, 31, 61)).
Proof. vm_compute. repeat split; reflexivity. Qed.
Theorem lending_range_preserves_descriptor : forall buf start accept,
  shape ({filter_bytes}_post_buf buf start accept) = shape buf.
Proof. reflexivity. Qed.
"""
        _replay_view_proof(emitted, proof, "LendingRangeExits", [
            "lending_range_paths", "lending_range_preserves_descriptor",
        ], batch=batch)


def _returning_loop_out_initialization(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = (TOOLS / "tests" / "fixtures" / "lending-filter-out.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        gallina = elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina
        for assignment, return_site, name in (
            (b"            selectedIndex = i;\n", b"return Ok(ByteView(in selected));", "selectedIndex"),
            (b"    selectedIndex = len;\n", b"return Err(false);", "selectedIndex"),
            (b"            output = 7u8;\n", b"return 3u8;", "output"),
            (b"    output = 9u8;\n", b"return 4u8;", "output"),
        ):
            ensure(source.count(assignment) == 1, f"expected exactly one assignment {assignment!r}")
            invalid = source.replace(assignment, b"")
            with raises(HoldFastError, msg=f"the exit without initializing {name} was accepted") as failure:
                elaborate(invalid, parser.parse_source(compiled, invalid, surface=True))
            [site] = [(i, line.index(return_site) + 1)
                      for i, line in enumerate(invalid.splitlines(), 1) if return_site in line]
            error = failure.exception
            ensure(
                error.kind == "type" and (error.line, error.column) == site
                and f"cannot return before 'out' parameter '{name}' is initialized" in error.message,
                f"wrong refusal for uninitialized output: {error}",
            )

    [filter_bytes] = re.findall(r"^Definition (holdfast_d\d+_FirstNonZeroAndIndex) :", gallina, re.MULTILINE)
    [view_bytes] = re.findall(r"^Definition (holdfast_d\d+_ByteView_Bytes) :", gallina, re.MULTILINE)
    [fallback] = re.findall(r"^Definition (holdfast_d\d+_WriteOrFallback) :", gallina, re.MULTILINE)
    proof = rf"""
Import HoldFast_LendingFilterOut.
Local Definition byte := holdfast_int 0.
Local Definition word n := holdfast_mk_int 4 (holdfast_nat_to_bits 64 n).
Local Definition octet n := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Local Definition read s i := holdfast_int_to_nat 0 (holdfast_Span_Read byte s (word i)).
Local Definition buffer a b c n :=
  let initial := holdfast_mk_span byte (word 19) (word n) true true true holdfast_bs_empty in
  let write s i v := holdfast_Span_Write byte s (word i) (octet v) in
  write (write (write (write initial 0 a) 1 b) 2 c) 3 61.
Local Definition shape s :=
  (holdfast_int_to_nat 4 (holdfast_Span_Base byte s),
   holdfast_int_to_nat 4 (holdfast_Span_Length byte s),
   holdfast_Span_Tag byte s, holdfast_Span_CanRead byte s, holdfast_Span_CanWrite byte s).
Local Definition filter_observation chosen buf :=
  let view := match {filter_bytes} buf chosen with
              | inl error => inl error
              | inr selected =>
                let bytes := {view_bytes} selected in inr (read bytes 0, shape bytes)
              end in
  let post := {filter_bytes}_post_buf buf chosen in
  let index := holdfast_int_to_nat 4 ({filter_bytes}_post_selectedIndex buf chosen) in
  (view, index, shape post, (read post 0, read post 1, read post 2, read post 3)).
Theorem filter_initializes_index_and_restores_owner : forall placeholder,
  filter_observation placeholder (buffer 5 2 3 3) =
    (inr (5, (19, 1, true, true, false)), 0, (19, 3, true, true, true), (5, 2, 3, 61)) /\
  filter_observation placeholder (buffer 0 0 7 3) =
    (inr (7, (21, 1, true, true, false)), 2, (19, 3, true, true, true), (9, 9, 7, 61)) /\
  filter_observation placeholder (buffer 0 0 0 3) =
    (inl false, 3, (19, 3, true, true, true), (9, 9, 9, 61)) /\
  filter_observation placeholder (buffer 1 2 3 0) =
    (inl false, 0, (19, 0, true, true, true), (1, 2, 3, 61)).
Proof. intro placeholder. vm_compute. repeat split; reflexivity. Qed.
Local Definition fallback_observation placeholder steps early :=
  ({fallback} placeholder (word steps) early, {fallback}_post_output placeholder (word steps) early).
Theorem while_initializes_output : forall placeholder,
  fallback_observation placeholder 3 true = (octet 3, octet 7) /\
  fallback_observation placeholder 3 false = (octet 4, octet 9) /\
  fallback_observation placeholder 0 true = (octet 4, octet 9).
Proof. intro placeholder. vm_compute. repeat split; reflexivity. Qed.
"""
    _replay_view_proof(gallina, proof, "LendingFilterOut", [
        "filter_initializes_index_and_restores_owner", "while_initializes_output",
    ], batch=batch)


def _returning_while_view(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = (TOOLS / "tests" / "fixtures" / "returning-while-view.hf").read_bytes()
    early_return = b"            return first;"
    invalid_return = b"return second;"
    ensure(source.count(early_return) == 1, "expected one early return of the declared loan")
    invalid = source.replace(early_return, b"            " + invalid_return)
    with parser.cached_build(TOOLS.parent) as compiled:
        gallina = elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina
        with raises(HoldFastError, msg="the loop returned a borrow from an unrelated region") as failure:
            elaborate(invalid, parser.parse_source(compiled, invalid, surface=True))
        [site] = [
            (i, line.index(invalid_return) + 1)
            for i, line in enumerate(invalid.splitlines(), 1) if invalid_return in line
        ]
        error = failure.exception
        ensure(
            error.kind == "type" and (error.line, error.column) == site
            and "region ''b' does not outlive required region ''a'" in error.message,
            f"wrong refusal for the returning path: {error}",
        )

    [client] = re.findall(r"^Definition (holdfast_d\d+_SelectFirst) :", gallina, re.MULTILINE)
    [pair] = re.findall(r"^Definition (holdfast_d\d+_Pair_ctor) :", gallina, re.MULTILINE)
    proof = rf"""
Import HoldFast_ReturningWhileView.
Local Definition word n := holdfast_mk_int 4 (holdfast_nat_to_bits 64 n).
Local Definition octet n := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Local Definition state count := {pair} (octet count) (octet 61).
Local Definition observe steps early :=
  ({client} (octet 5) (octet 9) (state 254) (word steps) early,
   {client}_post_state (octet 5) (octet 9) (state 254) (word steps) early).
Example returning_while_view_observations :
  observe 3 true = (octet 5, state 255) /\
  observe 3 false = (octet 5, state 1) /\
  observe 0 true = (octet 5, state 254).
Proof. vm_compute. repeat split; reflexivity. Qed.
"""
    _replay_view_proof(gallina, proof, "ReturningWhileView", ["returning_while_view_observations"], batch=batch)


def _returning_while_span(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = (TOOLS / "tests" / "fixtures" / "returning-while-span.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        gallina = elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina
        for anchor, replacement, marker, message in (
            (
                b"i = i + 1usize;", b"i = i;", b"decreases steps - i",
                "could not be proved to strictly decrease on inductive step",
            ),
            (
                b"decreases steps - i", b"decreases 0usize", b"decreases 0usize",
                "measure must be positive in an active iteration",
            ),
            (
                b"invariant i <= steps", b"invariant i <= steps\n        invariant i == 0usize",
                b"invariant i == 0usize", "could not be established on loop inductive step",
            ),
            (
                b"i = i + 1usize;", b"buf = buf.Slice(0usize, 0usize);\n            i = i + 1usize;",
                b"invariant buf.Length == len", "could not be established on loop inductive step",
            ),
            (
                b"return buf[i];", b"buf = buf.Slice(0usize, 0usize);\n            return 8u8;",
                b"ref Span<byte> buf, usize steps, bool early", "assertion could not be established",
            ),
            (
                b"count = 1usize + count;", b"count = count;", b"decreases limit - count",
                "could not be proved to strictly decrease on inductive step",
            ),
        ):
            ensure(source.count(anchor) == 1, "expected one edited loop statement or contract")
            invalid = source.replace(anchor, replacement)
            with raises(HoldFastError, msg="an invalid while continuation reached Gallina emission") as failure:
                elaborate(invalid, parser.parse_source(compiled, invalid, surface=True))
            line, column = next(
                (line, content.index(marker) + 1)
                for line, content in enumerate(invalid.splitlines(), 1) if marker in content
            )
            error = failure.exception
            ensure(error.kind == "type" and (error.line, error.column) == (line, column) and message in error.message,
                   f"wrong refusal for the returning loop contract: {error}")

    [client] = re.findall(r"^Definition (holdfast_d\d+_WritePrefix) :", gallina, re.MULTILINE)
    [caller] = re.findall(r"^Definition (holdfast_d\d+_WriteAfterPrefix) :", gallina, re.MULTILINE)
    [joined] = re.findall(r"^Definition (holdfast_d\d+_CountJoined) :", gallina, re.MULTILINE)
    proof = rf"""
Import HoldFast_ReturningWhileSpan.
Local Definition word n := holdfast_mk_int 4 (holdfast_nat_to_bits 64 n).
Local Definition octet n := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Local Definition input :=
  let initial := holdfast_mk_span (holdfast_int 0) (word 23) (word 4) true true true holdfast_bs_empty in
  let write s i n := holdfast_Span_Write _ s (word i) (octet n) in
  write (write (write (write initial 0 31) 1 32) 2 33) 3 34.
Local Definition bytes (s : holdfast_Span (holdfast_int 0)) :=
  let read i := holdfast_int_to_nat 0 (holdfast_Span_Read _ s (word i)) in
  (read 0, read 1, read 2, read 3).
Local Definition byte_span := holdfast_Span (holdfast_int 0).
Local Definition observe
    (program : byte_span -> holdfast_int 4 -> bool -> holdfast_int 0)
    (post : byte_span -> holdfast_int 4 -> bool -> byte_span) (steps : nat) (early : bool) :=
  (program input (word steps) early, bytes (post input (word steps) early)).
Example returning_while_span_observations :
  observe {client} {client}_post_buf 0 true = (octet 4, (31, 32, 33, 34)) /\
  observe {client} {client}_post_buf 3 true = (octet 9, (9, 32, 33, 34)) /\
  observe {client} {client}_post_buf 3 false = (octet 4, (9, 9, 9, 34)) /\
  observe {caller} {caller}_post_buf 0 true = (octet 4, (7, 32, 33, 34)) /\
  observe {caller} {caller}_post_buf 3 true = (octet 9, (7, 32, 33, 34)) /\
  observe {caller} {caller}_post_buf 3 false = (octet 4, (7, 9, 9, 34)) /\
  {joined} (word 3) true false = word 3 /\
  {joined} (word 3) false false = word 3 /\
  {joined} (word 3) true true = word 1 /\
  {joined} (word 3) false true = word 1.
Proof. vm_compute. repeat split; reflexivity. Qed.
Local Definition descriptor (s : holdfast_Span (holdfast_int 0)) :=
  (holdfast_Span_Base _ s, holdfast_Span_Length _ s, holdfast_Span_Tag _ s,
   holdfast_Span_PermRead _ s, holdfast_Span_PermWrite _ s).
Theorem returning_while_span_restores_descriptor : forall buf steps early,
  descriptor ({client}_post_buf buf steps early) = descriptor buf /\
  descriptor ({caller}_post_buf buf steps early) = descriptor buf.
Proof. intros. split; reflexivity. Qed.
"""
    _replay_view_proof(gallina, proof, "ReturningWhileSpan",
                       ["returning_while_span_observations", "returning_while_span_restores_descriptor"], batch=batch)


def _subslice_disjoint_writeback(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = (TOOLS / "tests" / "fixtures" / "subslice-disjoint-writeback.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        gallina = elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina
        for invalid, needle, message in (
            (
                source.replace(b"requires (a + m <= b) || (b + n <= a)", b"requires a < buf.Length"),
                b"var right = buf.Slice(b, n);",
                "cannot prove mutable slice 'right' is disjoint from live mutable slice 'left' of 'buf'",
            ),
            (
                source.replace(
                    b"((a + m <= b) || (b + n <= a)) || (m == 0usize || n == 0usize)",
                    b"a < buf.Length",
                ),
                b"let right = ref buf.Slice(b, n);",
                "cannot prove mutable slice 'right' is disjoint from live mutable slice 'left' of 'buf'",
            ),
            (
                source.replace(b"    left[k1] = 11u8;", b"    left[k1] = 11u8;\n    buf.Fill(a, m, 99u8);"),
                b"return DualBytes(left[k1], right[k2]);",
                "cannot prove Span view read is disjoint from an update to 'buf'",
            ),
        ):
            parsed = parser.parse_source(compiled, invalid, surface=True)
            with raises(HoldFastError, msg="overlapping mutable sub-slice reached Gallina emission") as failure:
                elaborate(invalid, parsed)
            error = failure.exception
            target_line = next(num for num, line in enumerate(invalid.splitlines(), 1) if needle in line)
            ensure(error.kind == "type" and error.line == target_line and message in error.message,
                   f"wrong rejection for overlapping mutable sub-slice: {error.line}:{error.column}: {error}")

    [dual_var] = re.findall(r"^Definition (holdfast_d\d+_DualWriteVar) :", gallina, re.MULTILINE)
    [dual_let] = re.findall(r"^Definition (holdfast_d\d+_DualWriteRefLet) :", gallina, re.MULTILINE)
    [zero_fn] = re.findall(r"^Definition (holdfast_d\d+_ZeroLenSlices) :", gallina, re.MULTILINE)
    [left_proj] = re.findall(r"^Definition (holdfast_d\d+_DualBytes_Left) :", gallina, re.MULTILINE)
    [right_proj] = re.findall(r"^Definition (holdfast_d\d+_DualBytes_Right) :", gallina, re.MULTILINE)
    proof = rf"""
Import HoldFast_SubsliceDisjointWriteback.
Local Definition trial_index (n : nat) := holdfast_mk_int 4 (holdfast_nat_to_bits 64 n).
Local Definition trial_byte (n : nat) := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Local Definition trial_read := holdfast_Span_Read (holdfast_int 0).
Local Definition trial_buf :=
  let initial := holdfast_mk_span (holdfast_int 0) (trial_index 11) (trial_index 8) true true true holdfast_bs_empty in
  let wr s i v := holdfast_Span_Write (holdfast_int 0) s (trial_index i) (trial_byte v) in
  wr (wr (wr (wr (wr (wr (wr (wr initial 0 100) 1 101) 2 102) 3 103) 4 104) 5 105) 6 106) 7 107.
Local Definition observe_span (s : holdfast_Span (holdfast_int 0)) :=
  (holdfast_int_to_nat 0 (trial_read s (trial_index 0)),
   holdfast_int_to_nat 0 (trial_read s (trial_index 1)),
   holdfast_int_to_nat 0 (trial_read s (trial_index 2)),
   holdfast_int_to_nat 0 (trial_read s (trial_index 3)),
   holdfast_int_to_nat 0 (trial_read s (trial_index 4)),
   holdfast_int_to_nat 0 (trial_read s (trial_index 5)),
   holdfast_int_to_nat 0 (trial_read s (trial_index 6)),
   holdfast_int_to_nat 0 (trial_read s (trial_index 7))).
Theorem dual_var_writeback_and_frame :
  let r1 := {dual_var} trial_buf (trial_index 1) (trial_index 2) (trial_index 4) (trial_index 3) (trial_index 1) (trial_index 2) in
  let p1 := {dual_var}_post_buf trial_buf (trial_index 1) (trial_index 2) (trial_index 4) (trial_index 3) (trial_index 1) (trial_index 2) in
  let r2 := {dual_var} trial_buf (trial_index 5) (trial_index 2) (trial_index 1) (trial_index 2) (trial_index 0) (trial_index 1) in
  let p2 := {dual_var}_post_buf trial_buf (trial_index 5) (trial_index 2) (trial_index 1) (trial_index 2) (trial_index 0) (trial_index 1) in
  (holdfast_int_to_nat 0 ({left_proj} r1), holdfast_int_to_nat 0 ({right_proj} r1)) = (33, 44) /\
  observe_span p1 = (100, 101, 33, 103, 104, 105, 44, 107) /\
  (holdfast_int_to_nat 0 ({left_proj} r2), holdfast_int_to_nat 0 ({right_proj} r2)) = (33, 44) /\
  observe_span p2 = (100, 101, 44, 103, 104, 33, 106, 107).
Proof. vm_compute. repeat split; reflexivity. Qed.
Theorem dual_ref_let_and_zero_len_writeback :
  let r_let := {dual_let} trial_buf (trial_index 1) (trial_index 2) (trial_index 5) (trial_index 2) (trial_index 0) (trial_index 1) in
  let p_let := {dual_let}_post_buf trial_buf (trial_index 1) (trial_index 2) (trial_index 5) (trial_index 2) (trial_index 0) (trial_index 1) in
  let r_zero := {zero_fn} trial_buf (trial_index 3) (trial_index 2) (trial_index 4) (trial_index 1) in
  let p_zero := {zero_fn}_post_buf trial_buf (trial_index 3) (trial_index 2) (trial_index 4) (trial_index 1) in
  holdfast_int_to_nat 0 r_let = 12 /\
  observe_span p_let = (100, 5, 102, 103, 104, 105, 7, 107) /\
  holdfast_int_to_nat 0 r_zero = 77 /\
  observe_span p_zero = (100, 101, 102, 77, 104, 105, 106, 107).
Proof. vm_compute. repeat split; reflexivity. Qed.
Theorem dual_writeback_preserves_metadata : forall buf a m b n k1 k2,
  holdfast_Span_Base _ ({dual_var}_post_buf buf a m b n k1 k2) = holdfast_Span_Base _ buf /\
  holdfast_Span_Length _ ({dual_var}_post_buf buf a m b n k1 k2) = holdfast_Span_Length _ buf /\
  holdfast_Span_Tag _ ({dual_var}_post_buf buf a m b n k1 k2) = holdfast_Span_Tag _ buf.
Proof. intros buf a m b n k1 k2. repeat split; reflexivity. Qed.
"""
    _replay_view_proof(gallina, proof, "SubsliceDisjointWriteback", [
        "dual_var_writeback_and_frame",
        "dual_ref_let_and_zero_len_writeback",
        "dual_writeback_preserves_metadata",
    ], batch=batch)


def _field_and_multidim_borrows(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = (TOOLS / "tests" / "fixtures" / "field-and-multidim-borrows.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        gallina = elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina
        sibling_valid = source.replace(
            b"    if (resetOther) {\n        rows[j] = Seq.Empty<byte>();\n        return elem;\n    } else {\n        return elem;\n    }",
            b"    if (resetOther) {\n        rows[i] = Seq.Empty<byte>();\n        return 0u8;\n    } else {\n        return elem;\n    }",
        )
        elaborate(sibling_valid, parser.parse_source(compiled, sibling_valid, surface=True))
        for invalid, needle, message in (
            (
                source.replace(b"items[i].Payload = 9u8;", b"items[i].Header = 9u8;"),
                b"return h;",
                "cannot prove indexed borrow 'h' remains valid after update to owner 'items'",
            ),
            (
                source.replace(b"let p = ref items[i].Payload;", b"let p = ref items[i].Header;"),
                b"h = 4u8;",
                "cannot prove indexed borrow 'h' is disjoint from overlapping borrow of 'items'",
            ),
            (
                source.replace(b"requires r1 != r2 || c1 != c2", b"requires r1 < grid.Count"),
                b"return x;",
                "cannot prove indexed borrow 'x' remains valid after update to owner 'grid'",
            ),
            (
                source.replace(b"rows[j] = Seq.Empty<byte>();", b"rows[i] = Seq.Empty<byte>();"),
                b"return elem;",
                "cannot prove indexed borrow 'elem' remains valid after update to owner 'rows'",
            ),
        ):
            parsed = parser.parse_source(compiled, invalid, surface=True)
            with raises(HoldFastError, msg="conflicting field/2D/unstable borrow reached Gallina emission") as failure:
                elaborate(invalid, parsed)
            error = failure.exception
            target_line = next(num for num, line in enumerate(invalid.splitlines(), 1) if needle in line)
            ensure(error.kind == "type" and error.line == target_line and message in error.message,
                   f"wrong rejection for field/2D/unstable borrow: {error.line}:{error.column}: {error}")

    [entry_ctor] = re.findall(r"^Definition (holdfast_d\d+_Entry_ctor) :", gallina, re.MULTILINE)
    [entry_hdr] = re.findall(r"^Definition (holdfast_d\d+_Entry_Header) :", gallina, re.MULTILINE)
    [entry_pay] = re.findall(r"^Definition (holdfast_d\d+_Entry_Payload) :", gallina, re.MULTILINE)
    [split_fn] = re.findall(r"^Definition (holdfast_d\d+_SplitFieldsWrite) :", gallina, re.MULTILINE)
    [dual_fld] = re.findall(r"^Definition (holdfast_d\d+_DualFieldRefBorrows) :", gallina, re.MULTILINE)
    [grid_fn] = re.findall(r"^Definition (holdfast_d\d+_GridDisjunctiveGuard) :", gallina, re.MULTILINE)
    [dual_grid] = re.findall(r"^Definition (holdfast_d\d+_DualGridRefBorrows) :", gallina, re.MULTILINE)
    [row_fn] = re.findall(r"^Definition (holdfast_d\d+_PathSensitiveRowClear) :", gallina, re.MULTILINE)
    proof = rf"""
Import HoldFast_FieldAndMultidimBorrows.
Local Definition trial_byte (n : nat) := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Local Definition trial_seq2 (A : Type) (x y : A) :=
  holdfast_Seq_Append A (holdfast_Seq_Singleton A x) (holdfast_Seq_Singleton A y).
Local Definition default_entry := {entry_ctor} (trial_byte 0) (trial_byte 0).
Local Definition trial_items :=
  trial_seq2 _ ({entry_ctor} (trial_byte 11) (trial_byte 12)) ({entry_ctor} (trial_byte 21) (trial_byte 22)).
Local Definition trial_grid :=
  trial_seq2 _ (trial_seq2 _ (trial_byte 10) (trial_byte 20)) (trial_seq2 _ (trial_byte 30) (trial_byte 40)).
Theorem field_split_and_dual_writeback :
  let r_split := {split_fn} trial_items 0 in
  let p_split := {split_fn}_post_items trial_items 0 in
  let r_dual := {dual_fld} trial_items 1 in
  let p_dual := {dual_fld}_post_items trial_items 1 in
  let e0 := holdfast_Seq_At _ default_entry p_split 0 in
  let e1s := holdfast_Seq_At _ default_entry p_split 1 in
  let e0d := holdfast_Seq_At _ default_entry p_dual 0 in
  let e1 := holdfast_Seq_At _ default_entry p_dual 1 in
  holdfast_int_to_nat 0 r_split = 11 /\
  holdfast_int_to_nat 0 ({entry_hdr} e0) = 11 /\
  holdfast_int_to_nat 0 ({entry_pay} e0) = 9 /\
  holdfast_int_to_nat 0 ({entry_hdr} e1s) = 21 /\
  holdfast_int_to_nat 0 ({entry_pay} e1s) = 22 /\
  holdfast_int_to_nat 0 r_dual = 13 /\
  holdfast_int_to_nat 0 ({entry_hdr} e0d) = 11 /\
  holdfast_int_to_nat 0 ({entry_pay} e0d) = 12 /\
  holdfast_int_to_nat 0 ({entry_hdr} e1) = 4 /\
  holdfast_int_to_nat 0 ({entry_pay} e1) = 9.
Proof. vm_compute. repeat split; reflexivity. Qed.
Theorem grid_2d_and_row_clear_replay :
  let read_cell g r c :=
    holdfast_int_to_nat 0 (holdfast_Seq_At _ (trial_byte 0) (holdfast_Seq_At _ (holdfast_Seq_Empty _) g r) c) in
  let r_grid1 := {grid_fn} trial_grid 0 1 0 0 in
  let p_grid1 := {grid_fn}_post_grid trial_grid 0 1 0 0 in
  let r_grid2 := {dual_grid} trial_grid 0 1 1 0 in
  let p_grid2 := {dual_grid}_post_grid trial_grid 0 1 1 0 in
  let r_clear := {row_fn} trial_grid 0 1 true in
  let p_clear := {row_fn}_post_rows trial_grid 0 1 true in
  let r_keep := {row_fn} trial_grid 0 1 false in
  let p_keep := {row_fn}_post_rows trial_grid 0 1 false in
  holdfast_int_to_nat 0 r_grid1 = 20 /\
  (read_cell p_grid1 0 0, read_cell p_grid1 0 1, read_cell p_grid1 1 0, read_cell p_grid1 1 1) = (7, 20, 30, 40) /\
  holdfast_int_to_nat 0 r_grid2 = 10 /\
  (read_cell p_grid2 0 0, read_cell p_grid2 0 1, read_cell p_grid2 1 0, read_cell p_grid2 1 1) = (10, 3, 7, 40) /\
  holdfast_int_to_nat 0 r_clear = 10 /\
  holdfast_Seq_Count _ (holdfast_Seq_At _ (holdfast_Seq_Empty _) p_clear 1) = 0 /\
  read_cell p_clear 0 0 = 10 /\
  holdfast_int_to_nat 0 r_keep = 10 /\
  read_cell p_keep 1 0 = 30.
Proof. vm_compute. repeat split; reflexivity. Qed.
"""
    _replay_view_proof(gallina, proof, "FieldAndMultidimBorrows", [
        "field_split_and_dual_writeback",
        "grid_2d_and_row_clear_replay",
    ], batch=batch)


def _nested_projection_loans(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = b"""module NestedProjectionLoans;

public record Payload(byte Value, byte Frame);
public record Packet(Payload Data, byte Marker);
public record Envelope(Packet Body, byte Header);

public byte Rewrite(ref Envelope owner) {
    let part = ref owner.Body;
    (part).Data = Payload(3u8, (part.Data).Frame);
    let byte copied = (part.Data).Value;
    let refreshed = ref owner.Body.Data.Value;
    refreshed = 9u8;
    return copied;
}

public byte ReadCell(in Seq<Seq<byte>> data, Nat row, Nat column)
    requires row < data.Count && column < data[row].Count
{
    let rows = in data;
    return (rows[row])[column];
}

private Unit SetFrame(ref byte frame) { frame = 8u8; }

public byte RewriteItems(ref Seq<Payload> items)
    requires 1 < items.Count
{
    let collection = ref items;
    collection[0] = Payload(3u8, 4u8);
    let item = ref items[1];
    SetFrame(ref item.Frame);
    let field = ref item.Value;
    field = 7u8;
    return items[1].Value;
}
"""
    invalid = source.replace(
        b"    let byte copied = (part.Data).Value;\n    let refreshed = ref owner.Body.Data.Value;",
        b"    let refreshed = ref owner.Body.Data.Value;\n    let byte copied = (part.Data).Value;",
    )
    with parser.cached_build(TOOLS.parent) as compiled:
        ast = parser.parse_source(compiled, source, surface=True)
        lowered = loans.lower_function(ast, "Rewrite")
        projected = loans.Place("owner", ("Body", "Data", "Value"))
        events = {node.event: node.name for node in lowered.graph.nodes}
        grouped_write = loans.Access(loans.Place("owner", ("Body", "Data")), "write", via="part")
        nested_read = loans.Access(projected, "read", via="part")
        ensure(grouped_write in events and nested_read in events, "projected access lost the borrow route")
        [path] = loans.analyze(lowered.owners, lowered.graph).paths
        ensure(not path.issues and [end.node for end in path.restorations if end.loan == "part"]
               == [events[nested_read]], f"borrow was not restored at the last projected read: {path}")
        indexed = loans.lower_function(ast, "ReadCell")
        cell = loans.Access(loans.Place("data", ("@row", "@column")), "read", via="rows")
        reads = [node.event for node in indexed.graph.nodes if isinstance(node.event, loans.Access)]
        ensure(reads == [loans.Access(loans.Place("row"), "read"), loans.Access(loans.Place("column"), "read"), cell],
               f"grouping changed index evaluation or the loan route: {reads}")
        inferred = source.replace(b"let byte copied", b"let copied")
        gallina = elaborate(inferred, parser.parse_source(compiled, inferred, surface=True)).gallina

        invalid_ast = parser.parse_source(compiled, invalid, surface=True)
        invalid_lowered = loans.lower_function(invalid_ast, "Rewrite")
        [invalid_path] = loans.analyze(invalid_lowered.owners, invalid_lowered.graph).paths
        [issue] = [item for item in invalid_path.issues if item.kind == "competing-loans"]
        ensure(issue.origin_node is not None and issue.live_use_node is not None,
               f"overlap did not identify the live loan route: {issue}")
        for node, expected in ((issue.origin_node, b"let part"), (issue.node, b"owner.Body.Data.Value"),
                               (issue.live_use_node, b"(part.Data).Value")):
            start, end = cast("list[int]", invalid_lowered.node_sites[cast("str", node)]["span"])
            ensure(expected in invalid[start:end], f"incorrect conflict span: {invalid[start:end]!r}")
        with raises(HoldFastError, msg="conflicting nested loan reached Gallina emission") as failure:
            elaborate(invalid, invalid_ast)
        ensure(failure.exception.kind == "type" and failure.exception.line == 10,
               f"wrong rejection for nested loan conflict: {failure.exception}")
        bounded = b"""module BoundedLoan;
public record Cap(byte Value) invariant Small: this.Value < 4u8;
public Unit Write(ref Seq<Cap> items) requires 0 < items.Count {
    let item = ref items[0];
    item.Value = 3u8;
}
"""
        elaborate(bounded, parser.parse_source(compiled, bounded, surface=True))
        outside = bounded.replace(b"3u8", b"4u8")
        with raises(HoldFastError, msg="indexed write bypassed the element invariant") as failure:
            elaborate(outside, parser.parse_source(compiled, outside, surface=True))
        ensure(failure.exception.kind == "type" and "invariant 'Small'" in failure.exception.message,
               f"wrong rejection for an invalid indexed field update: {failure.exception}")

    [payload] = re.findall(r"^Definition (holdfast_d\d+_Payload_ctor) :", gallina, re.MULTILINE)
    [packet] = re.findall(r"^Definition (holdfast_d\d+_Packet_ctor) :", gallina, re.MULTILINE)
    [envelope] = re.findall(r"^Definition (holdfast_d\d+_Envelope_ctor) :", gallina, re.MULTILINE)
    [rewrite] = re.findall(r"^Definition (holdfast_d\d+_Rewrite) :", gallina, re.MULTILINE)
    [read_cell] = re.findall(r"^Definition (holdfast_d\d+_ReadCell) :", gallina, re.MULTILINE)
    [rewrite_items] = re.findall(r"^Definition (holdfast_d\d+_RewriteItems) :", gallina, re.MULTILINE)
    proof = rf"""
Import HoldFast_NestedProjectionLoans.
Local Definition trial_byte (n : nat) := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Local Definition trial_owner (n : nat) :=
  {envelope} ({packet} ({payload} (trial_byte n) (trial_byte 6)) (trial_byte 7)) (trial_byte 8).
Theorem nested_projection_replay :
  holdfast_int_to_nat 0 ({rewrite} (trial_owner 1)) = 3 /\
  {rewrite}_post_owner (trial_owner 1) = trial_owner 9.
Proof. vm_compute. split; reflexivity. Qed.
Theorem grouped_index_replay :
  let row := holdfast_Seq_Singleton _ (trial_byte 5) in
  let grid := holdfast_Seq_Singleton _ row in
  holdfast_int_to_nat 0 ({read_cell} grid 0 0) = 5.
Proof. reflexivity. Qed.
Theorem indexed_reborrow_writeback :
  let entry x y := {payload} (trial_byte x) (trial_byte y) in
  let pair a b := holdfast_Seq_Append _ (holdfast_Seq_Singleton _ a) (holdfast_Seq_Singleton _ b) in
  let items := pair (entry 1 2) (entry 5 6) in
  holdfast_int_to_nat 0 ({rewrite_items} items) = 7 /\
  {rewrite_items}_post_items items = pair (entry 3 4) (entry 7 8).
Proof. vm_compute. split; reflexivity. Qed.
"""
    _replay_view_proof(gallina, proof, "NestedProjectionLoans",
                       ["nested_projection_replay", "grouped_index_replay", "indexed_reborrow_writeback"], batch=batch)


def _loop_cursor_reborrow(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = (TOOLS / "tests" / "fixtures" / "loop-cursor-reborrow.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        gallina = elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina
        for invalid, needle, message in (
            (
                source.replace(
                    b"let hit = buf.Slice(i, 1usize).ReadOnly();\n            return Ok(ByteView(in hit));",
                    b"let hit = buf.Slice(i, 1usize).ReadOnly();\n            buf[i] = 7u8;\n            return Ok(ByteView(in hit));",
                ),
                b"return Ok(ByteView(in hit));",
                "cannot prove returned slice is disjoint from an update to 'buf'",
            ),
            (
                source.replace(
                    b"let sub = buf.Slice(i, 1usize);\n            return Ok(ByteView(in sub.ReadOnly()));",
                    b"let sub = buf.Slice(i, 1usize);\n            buf[i] = 7u8;\n            return Ok(ByteView(in sub.ReadOnly()));",
                ),
                b"return Ok(ByteView(in sub.ReadOnly()));",
                "cannot prove returned slice is disjoint from an update to 'buf'",
            ),
            (
                source.replace(
                    b"    let len = buf.Length;\n    foreach (let i in 0usize..len)\n        invariant buf.CanRead\n        invariant buf.CanWrite\n        invariant buf.Length == len\n    {\n        var cell = buf.Slice(i, 1usize);\n        cell[0usize] = 3u8;\n    }\n    return buf[0usize];",
                    b"    let len = buf.Length;\n    let head = buf.Slice(0usize, 1usize).ReadOnly();\n    foreach (let i in 0usize..len)\n        invariant buf.CanRead\n        invariant buf.CanWrite\n        invariant buf.Length == len\n    {\n        var cell = buf.Slice(i, 1usize);\n        cell[0usize] = 3u8;\n    }\n    return head[0usize];",
                ),
                b"return head[0usize];",
                "cannot prove Span view read is disjoint from an update to 'buf'",
            ),
        ):
            parsed = parser.parse_source(compiled, invalid, surface=True)
            with raises(HoldFastError, msg="conflicting loop cursor borrow reached Gallina emission") as failure:
                elaborate(invalid, parsed)
            error = failure.exception
            target_line = next(num for num, line in enumerate(invalid.splitlines(), 1) if needle in line)
            ensure(error.kind == "type" and error.line == target_line and message in error.message,
                   f"wrong rejection for loop cursor borrow: {error.line}:{error.column}: {error}")

    [scan_fn] = re.findall(r"^Definition (holdfast_d\d+_ScanMarkAndReturnView) :", gallina, re.MULTILINE)
    [mut_fn] = re.findall(r"^Definition (holdfast_d\d+_ForeachCursorMutReturn) :", gallina, re.MULTILINE)
    [fill_fn] = re.findall(r"^Definition (holdfast_d\d+_ShrinkingCursorFill) :", gallina, re.MULTILINE)
    [view_ty] = re.findall(r"^Definition (holdfast_d\d+_ByteView) :", gallina, re.MULTILINE)
    [view_proj] = re.findall(r"^Definition (holdfast_d\d+_ByteView_Bytes) :", gallina, re.MULTILINE)
    proof = rf"""
Import HoldFast_LoopCursorReborrow.
Local Definition trial_index (n : nat) := holdfast_mk_int 4 (holdfast_nat_to_bits 64 n).
Local Definition trial_byte (n : nat) := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Local Definition trial_read := holdfast_Span_Read (holdfast_int 0).
Local Definition trial_buf a b c d :=
  let initial := holdfast_mk_span (holdfast_int 0) (trial_index 23) (trial_index 4) true true true holdfast_bs_empty in
  let wr s i v := holdfast_Span_Write (holdfast_int 0) s (trial_index i) (trial_byte v) in
  wr (wr (wr (wr initial 0 a) 1 b) 2 c) 3 d.
Local Definition observe_span (s : holdfast_Span (holdfast_int 0)) :=
  (holdfast_int_to_nat 0 (trial_read s (trial_index 0)),
   holdfast_int_to_nat 0 (trial_read s (trial_index 1)),
   holdfast_int_to_nat 0 (trial_read s (trial_index 2)),
   holdfast_int_to_nat 0 (trial_read s (trial_index 3))).
Local Definition observe_res (res : bool + {view_ty}) :=
  match res with
  | inr view => Some (holdfast_int_to_nat 0 (trial_read ({view_proj} view) (trial_index 0)))
  | inl _ => None
  end.
Theorem loop_cursor_reborrow_observations :
  let b1 := trial_buf 5 6 7 8 in
  let b2 := trial_buf 5 6 0 8 in
  observe_res ({scan_fn} b1 (trial_byte 7)) = Some 7 /\
  observe_span ({scan_fn}_post_buf b1 (trial_byte 7)) = (1, 1, 7, 8) /\
  observe_res ({scan_fn} b1 (trial_byte 99)) = None /\
  observe_span ({scan_fn}_post_buf b1 (trial_byte 99)) = (1, 1, 1, 1) /\
  observe_res ({mut_fn} b2 (trial_byte 0)) = Some 10 /\
  observe_span ({mut_fn}_post_buf b2 (trial_byte 0)) = (2, 2, 10, 8) /\
  observe_res ({mut_fn} b2 (trial_byte 99)) = None /\
  observe_span ({mut_fn}_post_buf b2 (trial_byte 99)) = (2, 2, 2, 2) /\
  holdfast_int_to_nat 0 ({fill_fn} b1) = 3 /\
  observe_span ({fill_fn}_post_buf b1) = (3, 3, 3, 3).
Proof. vm_compute. repeat split; reflexivity. Qed.
Theorem loop_cursor_preserves_metadata : forall buf target,
  holdfast_Span_Length _ ({scan_fn}_post_buf buf target) = holdfast_Span_Length _ buf /\
  holdfast_Span_Length _ ({mut_fn}_post_buf buf target) = holdfast_Span_Length _ buf /\
  holdfast_Span_Length _ ({fill_fn}_post_buf buf) = holdfast_Span_Length _ buf.
Proof. intros buf target. repeat split; reflexivity. Qed.
"""
    _replay_view_proof(gallina, proof, "LoopCursorReborrow", [
        "loop_cursor_reborrow_observations",
        "loop_cursor_preserves_metadata",
    ], batch=batch)


def _higher_ranked_view_callback(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = (TOOLS / "tests" / "fixtures" / "higher-ranked-view-callback.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        gallina = elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina
        provider = b"""module CallbackTypes;
public alias Select = Fn<region 'a, region 'b>(in<'a> byte, in<'b> byte) -> in<'a> byte;
"""
        client = b"""module CallbackClient;
import CallbackTypes as API;
public API.Select Keep(Fn<region 'x, region 'y>(in<'x> byte, in<'y> byte) -> in<'x> byte select) => select;
"""

        def check_client(candidate: bytes) -> None:
            elaborate_package([(src, parser.parse_source(compiled, src, surface=True)) for src in (provider, candidate)])

        check_client(client)
        factory = b"""module CallbackClient;
import CallbackTypes as API;
public API.Select Build() => Fn<region 'x, region 'y>(in<'x> byte a, in<'y> byte b) -> in<'x> byte => a;
"""
        check_client(factory)
        inferred = factory.split(b"Build() =>")[0] + b"Build() => (a, b) => a;"
        check_client(inferred)
        for invalid in (client.replace(b"-> in<'x>", b"-> in<'y>"), client.replace(b"-> in<'x> byte", b"-> byte"),
                        factory.replace(b"=> a;", b"=> b;"), inferred.replace(b"=> a;", b"=> b;")):
            with raises(HoldFastError, msg="callback changed the result's region in an imported alias") as mismatch:
                check_client(invalid)
            ensure(mismatch.exception.kind == "type" and "higher-ranked region" in mismatch.exception.message,
                   f"wrong region mismatch refusal: {mismatch.exception}")
        escape_return = source + b"""
public in<'outer> Span<byte> EscapeReturn<region 'outer>(
    in<'outer> Span<byte> buf,
    Fn<region 'fresh>(in<'fresh> Span<byte>) -> in<'fresh> Span<byte> select
)
    requires buf.CanRead
{
    return select(in buf);
}
"""
        for invalid, needle, message in (
            (
                source.replace(
                    b"    let selected = makeView(in buf);",
                    b"    var saved = ByteView(in buf.ReadOnly());\n"
                    b"    saved = makeView(in buf);\n"
                    b"    let selected = makeView(in buf);",
                ),
                b"saved = makeView(in buf);",
                "cannot assign value from higher-ranked callback region to outer binding 'saved'",
            ),
            (
                escape_return,
                b"return select(in buf);",
                "cannot return value borrowing higher-ranked callback region outside its invocation",
            ),
            (
                source.replace(
                    b"Fn<region 'r>(in<'r> Span<byte> s) -> in<'r> Span<byte> => s",
                    b"Fn<region 'r>(in<'r> Span<byte> s) -> in<'r> Span<byte> => buf",
                ),
                b"ApplyFreshRead(in buf, Fn<region 'r>(in<'r> Span<byte> s) -> in<'r> Span<byte> => buf, idx);",
                "cannot capture or escape outer region binding 'buf' in higher-ranked callback",
            ),
            (
                source.replace(
                    b"Fn<region 'fresh>(in<'fresh> Span<byte>) -> in<'fresh> Span<byte> select",
                    b"Fn<region 'fresh>(in<'fresh> Span<byte>) -> in<'outer> Span<byte> select",
                ),
                b"ApplyFreshRead(in buf, Fn<region 'r>(in<'r> Span<byte> s) -> in<'r> Span<byte> => s, idx);",
                "cannot escape higher-ranked region",
            ),
            (
                source.replace(
                    b"    return ApplyFreshRead(in buf, Fn<region 'r>(in<'r> Span<byte> s) -> in<'r> Span<byte> => s, idx);",
                    b"    var count = 0usize;\n"
                    b"    return ApplyFreshRead(in buf, Fn<region 'r>(in<'r> Span<byte> s) -> in<'r> Span<byte> => "
                    b"{ count = 1usize; return s; }, idx);",
                ),
                b"count = 1usize;",
                "cannot mutate outer variable 'count' inside higher-ranked callback",
            ),
        ):
            parsed = parser.parse_source(compiled, invalid, surface=True)
            with raises(HoldFastError, msg="escaping higher-ranked callback region reached Gallina emission") as failure:
                elaborate(invalid, parsed)
            error = failure.exception
            target_line = next(num for num, line in enumerate(invalid.splitlines(), 1) if needle in line)
            ensure(error.kind == "type" and error.line == target_line and message in error.message,
                   f"wrong rejection for escaping higher-ranked callback: {error.line}:{error.column}: {error}")

    [apply_fresh] = re.findall(r"^Definition (holdfast_d\d+_ApplyFreshRead) :", gallina, re.MULTILINE)
    [apply_id] = re.findall(r"^Definition (holdfast_d\d+_ApplyIdentity) :", gallina, re.MULTILINE)
    [apply_first] = re.findall(r"^Definition (holdfast_d\d+_ApplyFirstByte) :", gallina, re.MULTILINE)
    [apply_bv] = re.findall(r"^Definition (holdfast_d\d+_ApplyByteViewCallback) :", gallina, re.MULTILINE)
    [bv_ctor] = re.findall(r"^Definition (holdfast_d\d+_ByteView_ctor) :", gallina, re.MULTILINE)
    [bv_proj] = re.findall(r"^Definition (holdfast_d\d+_ByteView_Bytes) :", gallina, re.MULTILINE)
    [use_bv] = re.findall(r"^Definition (holdfast_d\d+_UseByteViewIdentity) :", gallina, re.MULTILINE)
    proof = rf"""
Import HoldFast_HigherRankedViewCallback.
Local Definition trial_index (n : nat) := holdfast_mk_int 4 (holdfast_nat_to_bits 64 n).
Local Definition trial_byte (n : nat) := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Local Definition trial_read := holdfast_Span_Read (holdfast_int 0).
Theorem higher_ranked_identity_functional : forall buf idx,
  holdfast_Span_CanRead (holdfast_int 0) buf = true ->
  holdfast_int_lt 4 idx (holdfast_Span_Length (holdfast_int 0) buf) = true ->
  {apply_fresh} buf (fun s => s) idx = trial_read buf idx /\
  {apply_id} buf idx = trial_read buf idx /\
  {use_bv} buf idx = trial_read buf idx.
Proof.
  intros buf idx Hread Hlt.
  unfold {apply_id}, {use_bv}, {apply_fresh}, {apply_bv}, {bv_proj}, {bv_ctor}, holdfast_and, trial_read.
  cbv beta.
  simpl fst.
  rewrite Hread, Hlt.
  repeat split; reflexivity.
Qed.
Local Definition trial_buf :=
  let initial := holdfast_mk_span (holdfast_int 0) (trial_index 29) (trial_index 4) true true false holdfast_bs_empty in
  let wr s i v := holdfast_Span_Write (holdfast_int 0) s (trial_index i) (trial_byte v) in
  wr (wr (wr (wr initial 0 41) 1 42) 2 43) 3 44.
Theorem higher_ranked_callback_observations :
  holdfast_int_to_nat 0 ({apply_id} trial_buf (trial_index 2)) = 43 /\
  holdfast_int_to_nat 0 ({apply_first} trial_buf) = 42 /\
  holdfast_int_to_nat 0 ({use_bv} trial_buf (trial_index 3)) = 44.
Proof. vm_compute. repeat split; reflexivity. Qed.
"""
    _replay_view_proof(gallina, proof, "HigherRankedViewCallback", [
        "higher_ranked_identity_functional",
        "higher_ranked_callback_observations",
    ], batch=batch)


def _linked_resource_error(source: bytes, parsed: object, error: HoldFastError, rule: DiagnosticRule,
                           origin: int, conflict: int) -> None:
    spans = error.related_spans
    ensure(error.rule == rule and len(spans) >= 2 and error.source_span == spans[1]
           and (spans[0][0], spans[1][0]) == (origin, conflict),
           f"wrong {rule} sites: {spans}, expected {origin} then {conflict}, got {error}")
    ensure(diagnostic_session.is_loan_or_resource_error(HoldFastError("type", 1, 1, "", rule=rule)),
           f"{rule} classification depends on message keywords")
    report = diagnostic_session.extract_loan_conflict(source, error, parsed=parsed)
    ensure(report is not None and report["conflictSpans"] == [list(span) for span in spans],
           f"extraction lost the checked {rule} spans: {report}")
    session = diagnostic_session.DiagnosticSession()
    session.update_document(source)
    result = session.check_current(TOOLS.parent, replay_rocq=False)
    trace = tuple(source[start:end].decode("utf-8") for start, end in spans)
    ensure(result.status == "refused" and len(result.goals) == 1 and not result.certificates
           and result.goals[0].kind == "loan-conflict" and result.goals[0].span == spans[1]
           and result.goals[0].conflict_spans == spans and result.goals[0].trace == trace,
           f"diagnostic session lost the {rule} conflict: {result}")


def _two_phase_receiver_replay(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = b"""// SPDX-License-Identifier: Apache-2.0
module TwoPhaseReceiver;

public record ByteBox(byte Count, byte Accum);

public interface CounterOps {
    public byte ReadCount(in This self);
    public byte MutateCount(ref This self);
    public Unit Update(ref This self, byte delta);
    public Unit UpdateFromView(ref This self, in byte delta);
}

public impl ByteBox : CounterOps {
    public byte ReadCount(in ByteBox self) {
        return self.Count;
    }

    public byte MutateCount(ref ByteBox self) {
        self = ByteBox(self.Count.WrappingAdd(2u8), self.Accum);
        return self.Count;
    }

    public Unit Update(ref ByteBox self, byte delta) {
        self = ByteBox(self.Count.WrappingAdd(1u8), self.Accum.WrappingAdd(delta));
        return ();
    }

    public Unit UpdateFromView(ref ByteBox self, in byte delta) {
        self = ByteBox(self.Count.WrappingAdd(1u8), self.Accum.WrappingAdd(delta));
        return ();
    }
}

public interface FieldOps {
    public Unit AddCount(ref This self, in byte count);
}

public impl byte : FieldOps {
    public Unit AddCount(ref byte self, in byte count) {
        self = self.WrappingAdd(count);
        return ();
    }
}

private byte BumpOther(ref ByteBox other) {
    other = ByteBox(other.Count.WrappingAdd(10u8), other.Accum);
    return other.Count;
}

public ByteBox TwoPhaseSelfRead(ref ByteBox buf) {
    buf.Update(buf.ReadCount());
    return buf;
}

public ByteBox TwoPhaseEffectfulArg(ref ByteBox buf, ref ByteBox other) {
    buf.Update(BumpOther(ref other));
    return buf;
}

public ByteBox TwoPhaseDisjointFieldView(ref ByteBox buf) {
    buf.Accum.AddCount(in buf.Count);
    return buf;
}
"""
    with parser.cached_build(TOOLS.parent) as compiled:
        gallina = elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina
        for old_stmt, new_stmt, column_needle, message in (
            (
                b"    buf.Update(buf.ReadCount());",
                b"    buf.Update(BumpOther(ref buf));",
                b"ref buf",
                "conflicting-receiver-reservation",
            ),
            (
                b"    buf.Update(buf.ReadCount());",
                b"    buf.Update(buf.MutateCount());",
                b"buf.MutateCount()",
                "conflicting-receiver-reservation",
            ),
            (
                b"    buf.Update(buf.ReadCount());",
                b"    buf.UpdateFromView(in buf.Count);",
                b"buf.UpdateFromView",
                "competing-loans",
            ),
            (
                b"    buf.Accum.AddCount(in buf.Count);",
                b"    buf.Accum.AddCount(in buf.Accum);",
                b"buf.Accum.AddCount",
                "competing-loans",
            ),
        ):
            invalid = source.replace(old_stmt, new_stmt)
            parsed = parser.parse_source(compiled, invalid, surface=True)
            with raises(HoldFastError, msg="conflicting two-phase receiver access reached Gallina emission") as failure:
                elaborate(invalid, parsed)
            error = failure.exception
            target_line = next(num for num, line in enumerate(invalid.splitlines(), 1) if new_stmt in line)
            target_col = invalid.splitlines()[target_line - 1].index(column_needle) + 1
            ensure(
                error.kind == "type" and (error.line, error.column) == (target_line, target_col) and message in error.message,
                f"wrong rejection for two-phase receiver conflict: {error.line}:{error.column}: {error}",
            )
            if message == "conflicting-receiver-reservation":
                start = invalid.index(new_stmt)
                _linked_resource_error(invalid, parsed, error, DiagnosticRule.RECEIVER_RESERVATION,
                                       start + new_stmt.index(b"buf.Update"), start + new_stmt.index(column_needle))

    [box_ctor] = re.findall(r"^Definition (holdfast_d\d+_ByteBox_ctor) :", gallina, re.MULTILINE)
    [box_cnt] = re.findall(r"^Definition (holdfast_d\d+_ByteBox_Count) :", gallina, re.MULTILINE)
    [box_acc] = re.findall(r"^Definition (holdfast_d\d+_ByteBox_Accum) :", gallina, re.MULTILINE)
    [self_read] = re.findall(r"^Definition (holdfast_d\d+_TwoPhaseSelfRead) :", gallina, re.MULTILINE)
    [eff_arg] = re.findall(r"^Definition (holdfast_d\d+_TwoPhaseEffectfulArg) :", gallina, re.MULTILINE)
    [field_view] = re.findall(r"^Definition (holdfast_d\d+_TwoPhaseDisjointFieldView) :", gallina, re.MULTILINE)
    proof = rf"""
Import HoldFast_TwoPhaseReceiver.
Local Definition trial_byte (n : nat) := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Local Definition wrap_add := holdfast_int_wrap_add 0.
Theorem two_phase_eval_order_and_post_state : forall buf other,
  let r_self := {self_read} buf in
  let r_eff := {eff_arg} buf other in
  let p_other := {eff_arg}_post_other buf other in
  let r_fld := {field_view} buf in
  r_self = {box_ctor} (wrap_add ({box_cnt} buf) (trial_byte 1)) (wrap_add ({box_acc} buf) ({box_cnt} buf)) /\
  {self_read}_post_buf buf = r_self /\
  p_other = {box_ctor} (wrap_add ({box_cnt} other) (trial_byte 10)) ({box_acc} other) /\
  r_eff = {box_ctor} (wrap_add ({box_cnt} buf) (trial_byte 1))
                     (wrap_add ({box_acc} buf) (wrap_add ({box_cnt} other) (trial_byte 10))) /\
  {eff_arg}_post_buf buf other = r_eff /\
  r_fld = {box_ctor} ({box_cnt} buf) (wrap_add ({box_acc} buf) ({box_cnt} buf)) /\
  {field_view}_post_buf buf = r_fld.
Proof.
  intros buf other.
  repeat split; reflexivity.
Qed.
Theorem two_phase_concrete_observations :
  let b1 := {box_ctor} (trial_byte 5) (trial_byte 100) in
  let o1 := {box_ctor} (trial_byte 7) (trial_byte 50) in
  ({box_cnt} ({self_read} b1), {box_acc} ({self_read} b1)) = (trial_byte 6, trial_byte 105) /\
  ({box_cnt} ({eff_arg} b1 o1), {box_acc} ({eff_arg} b1 o1)) = (trial_byte 6, trial_byte 117) /\
  ({box_cnt} ({eff_arg}_post_other b1 o1), {box_acc} ({eff_arg}_post_other b1 o1)) = (trial_byte 17, trial_byte 50) /\
  ({box_cnt} ({field_view} b1), {box_acc} ({field_view} b1)) = (trial_byte 5, trial_byte 105).
Proof. vm_compute. repeat split; reflexivity. Qed.
"""
    _replay_view_proof(gallina, proof, "TwoPhaseReceiver", [
        "two_phase_eval_order_and_post_state",
        "two_phase_concrete_observations",
    ], batch=batch)


def _compound_receiver_view(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = (TOOLS / "tests" / "fixtures" / "compound-receiver-view.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        parsed = parser.parse_source(compiled, source, surface=True)
        gallina = elaborate(source, parsed).gallina
        for old, new, site, message in (
            (b"buf.Update(in audit);", b"buf.Update(in buf.Left);", b"buf.Update", "competing-loans"),
            (b"buf.Update(in audit);", b"buf.Update(in buf.Right);", b"buf.Update", "competing-loans"),
            (b"this.Left = this.Left.WrappingAdd(delta);", b"this.Audit = this.Left.WrappingAdd(delta);",
             b"this.Audit", "outside receiver view 'Payload'"),
            (b"return this.Left.WrappingAdd(this.Right);", b"return this.Audit;",
             b"this.Audit", "outside receiver view 'Payload'"),
            (b"this.Left = this.Left.WrappingAdd(delta);", b"this = Buffer(delta, delta, delta);",
             b"this", "cannot access the whole receiver"),
            (b"let ref byte audit = ref buf.Audit;", b"let ref byte audit = ref buf.Right;",
             b"buf.Total", "competing-loans"),
            (b"MarkAudit(ref buf.Audit)", b"MarkAudit(ref buf.Right)",
             b"ref buf.Right", "conflicting-receiver-reservation"),
        ):
            invalid = source.replace(old, new)
            with raises(HoldFastError, msg="invalid compound receiver reached Gallina emission") as failure:
                elaborate(invalid, parser.parse_source(compiled, invalid, surface=True))
            error = failure.exception
            at = invalid.index(site, invalid.index(new))
            line = invalid.count(b"\n", 0, at) + 1
            column = at - invalid.rfind(b"\n", 0, at)
            ensure(
                error.kind == "type" and (error.line, error.column) == (line, column) and message in error.message,
                f"wrong compound receiver rejection: {error.line}:{error.column}: {error}",
            )
        qualified = source.replace(b"buf.Update(in audit);", b"Buffer.Update(ref buf, in audit);")
        with raises(HoldFastError, msg="type-qualified compound receiver call bypassed writeback") as failure:
            elaborate(qualified, parser.parse_source(compiled, qualified, surface=True))
        ensure(failure.exception.kind == "unsupported" and "requires a value receiver" in failure.exception.message,
               f"wrong type-qualified receiver rejection: {failure.exception}")

        provider = source.split(b"public byte UpdateWithRetainedAudit", 1)[0].replace(
            b"public Unit Update(ref this.Payload, in byte delta) {",
            b"public Unit Update(ref this.Payload, in byte delta) ~> reads(this, delta), writes(this) {",
        )
        client = b"""module CompoundReceiverClient;
import CompoundReceiverView as API;
public byte Observe(ref API.Buffer buf)
    ~> reads(buf), writes(buf), calls(API.Buffer.Update)
{
    let in byte audit = in buf.Audit;
    buf.Update(in audit);
    return audit;
}
"""

        def linked(source: bytes) -> str:
            modules = [(item, parser.parse_source(compiled, item, surface=True)) for item in (provider, source)]
            return elaborate_package(modules)["CompoundReceiverClient"].gallina

        imported = linked(client)
        with raises(HoldFastError, msg="imported compound receiver lost its exclusive footprint") as failure:
            linked(client.replace(b"buf.Update(in audit);", b"buf.Update(in buf.Right);"))
        ensure(failure.exception.kind == "type" and "competing-loans" in failure.exception.message,
               f"wrong importing receiver rejection: {failure.exception}")

    [ctor] = re.findall(r"^Definition (holdfast_d\d+_Buffer_ctor) :", gallina, re.MULTILINE)
    [left] = re.findall(r"^Definition (holdfast_d\d+_Buffer_Left) :", gallina, re.MULTILINE)
    [right] = re.findall(r"^Definition (holdfast_d\d+_Buffer_Right) :", gallina, re.MULTILINE)
    [audit] = re.findall(r"^Definition (holdfast_d\d+_Buffer_Audit) :", gallina, re.MULTILINE)
    [update] = re.findall(r"^Definition (holdfast_d\d+_UpdateWithRetainedAudit) :", gallina, re.MULTILINE)
    [read] = re.findall(r"^Definition (holdfast_d\d+_ReadPayload) :", gallina, re.MULTILINE)
    [activate] = re.findall(r"^Definition (holdfast_d\d+_ReadBeforeActivation) :", gallina, re.MULTILINE)
    [write] = re.findall(r"^Definition (holdfast_d\d+_PreserveArgumentWrite) :", gallina, re.MULTILINE)
    [cancel] = re.findall(r"^Definition (holdfast_d\d+_CancelOrActivate) :", gallina, re.MULTILINE)
    proof = rf"""
Import HoldFast_CompoundReceiverView.
Local Definition add := holdfast_int_wrap_add 0.
Local Definition one := holdfast_mk_int 0 (holdfast_nat_to_bits 8 1).
Theorem compound_receiver_frame : forall buf value,
  {update} buf = {audit} buf /\
  {update}_post_buf buf = {ctor} (add ({left} buf) ({audit} buf)) (add ({right} buf) ({audit} buf)) ({audit} buf) /\
  {read} buf value = add ({left} buf) ({right} buf) /\
  {read}_post_buf buf value = {ctor} ({left} buf) ({right} buf) value /\
  (let total := add ({left} buf) ({right} buf) in
   {activate}_post_buf buf = {ctor} total total ({audit} buf)) /\
  (let marked := add ({audit} buf) one in
   {write}_post_buf buf = {ctor} marked marked marked).
Proof. intros. repeat split; reflexivity. Qed.
Theorem compound_receiver_argument_failure : forall buf value,
  {cancel} buf (inl false) = inl false /\
  {cancel}_post_buf buf (inl false) = buf /\
  {cancel} buf (inr value) = inr ({audit} buf) /\
  {cancel}_post_buf buf (inr value) = {ctor} value value ({audit} buf).
Proof. intros. repeat split; reflexivity. Qed.
"""
    _replay_view_proof(
        gallina, proof, "CompoundReceiverView", ["compound_receiver_frame", "compound_receiver_argument_failure"],
        batch=batch,
    )
    [imported_audit] = re.findall(r"^Definition (\w+_Buffer_Audit) :", imported, re.MULTILINE)
    [observe] = re.findall(r"^Definition (\w+_Observe) :", imported, re.MULTILINE)
    [post_this] = re.findall(r"^Definition (\w+_Buffer_Update_post_this) :", imported, re.MULTILINE)
    [imported_module] = re.findall(r"^Module (HoldFastPackage_\w+)\.$", imported, re.MULTILINE)
    ensure(f"Opaque {post_this}." in imported, "the importing caller could unfold the receiver writeback")
    _replay_view_proof(imported, rf"""
Import {imported_module}.
Theorem imported_receiver_frame : forall buf,
  {observe} buf = {imported_audit} buf /\
  {imported_audit} ({observe}_post_buf buf) = {imported_audit} buf.
Proof. intros. split; reflexivity. Qed.
""", "CompoundReceiverClient", ["imported_receiver_frame"], batch=batch, audit_module=imported_module)


def _exclusive_conditional_return_and_prophecy(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    fixtures = TOOLS / "tests" / "fixtures"
    source = (fixtures / "exclusive-conditional-return.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        gallina = elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina
        # Negative: mutating owner while returned ref borrow is still live
        bad_conflict = b"""// SPDX-License-Identifier: Apache-2.0
module ExclusiveReturnConflict;
public record EntryPair(byte First, byte Second);
public ref<'a> byte PickFirst<region 'a>(ref<'a> EntryPair pair) {
    return ref pair.First;
}
public byte UseAfterOwnerWrite(owned EntryPair pair) {
    var cur = pair;
    let r = PickFirst(ref cur);
    cur = EntryPair(1u8, 2u8);
    return r;
}
"""
        with raises(HoldFastError, msg="mutating cur while returned ref r is live must be rejected"):
            elaborate(bad_conflict, parser.parse_source(compiled, bad_conflict, surface=True))

    pair_ctor = next(iter(re.findall(r"Definition (\w+_EntryPair_ctor)\b", gallina)))
    pair_fst = next(iter(re.findall(r"Definition (\w+_EntryPair_First)\b", gallina)))
    pair_snd = next(iter(re.findall(r"Definition (\w+_EntryPair_Second)\b", gallina)))
    write_fn = next(iter(re.findall(r"Definition (\w+_WriteThroughReturnedRef)\b", gallina)))
    proof = f"""
Import HoldFast_ExclusiveConditionalReturn.
Local Definition trial_b (n : nat) : holdfast_int 0 :=
  holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Theorem exclusive_conditional_prophecy_ok :
  let p := {pair_ctor} (trial_b 3) (trial_b 4) in
  let r_true := {write_fn} p true (trial_b 55) in
  let r_false := {write_fn} p false (trial_b 66) in
  {pair_fst} r_true = trial_b 55 /\\
  {pair_snd} r_true = trial_b 4 /\\
  {pair_fst} r_false = trial_b 3 /\\
  {pair_snd} r_false = trial_b 66.
Proof. vm_compute. repeat split; reflexivity. Qed.
"""
    _replay_view_proof(gallina, proof, "ExclusiveConditionalReturn", [
        "exclusive_conditional_prophecy_ok",
    ], batch=batch)


def _lending_iterator_gat_and_hrtb(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    fixtures = TOOLS / "tests" / "fixtures"
    gat_src = (fixtures / "lending-iterator-gat.hf").read_bytes()
    hrtb_src = (fixtures / "fnmut-hrtb-callback.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        gat_gallina = elaborate(gat_src, parser.parse_source(compiled, gat_src, surface=True)).gallina
        hrtb_gallina = elaborate(hrtb_src, parser.parse_source(compiled, hrtb_src, surface=True)).gallina

        # Negative: FnOnce cannot be invoked twice
        bad_fnonce = b"""// SPDX-License-Identifier: Apache-2.0
module BadFnOnce;
public byte CallTwice(byte x, FnOnce<region 'r>(in<'r> byte) -> byte cb) {
    let a = cb(in x);
    let b = cb(in x);
    return a.WrappingAdd(b);
}
"""
        parsed = parser.parse_source(compiled, bad_fnonce, surface=True)
        with raises(HoldFastError, msg="FnOnce invoked twice must fail") as fnonce_err:
            elaborate(bad_fnonce, parsed)
        error = fnonce_err.exception
        ensure(error.line == 5 and "FnOnce" in error.message and "First invocation at line 4" in error.message,
               f"unexpected FnOnce error: {error}")
        call = b"cb(in x)"
        _linked_resource_error(bad_fnonce, parsed, error, DiagnosticRule.FNONCE_REUSE,
                               bad_fnonce.index(call), bad_fnonce.rindex(call))
        ensure([bad_fnonce[start:end] for start, end in error.related_spans] == [call, call],
               f"expected two complete callback calls: {error.related_spans}")
        repeatable = bad_fnonce.replace(b"FnOnce<", b"FnMut<")
        elaborate(repeatable, parser.parse_source(compiled, repeatable, surface=True))

        # Negative: higher-ranked region cannot escape through return
        bad_hrtb_escape = b"""// SPDX-License-Identifier: Apache-2.0
module BadHrtbEscape;
public byte EscapeHrtb(byte x, FnMut<region 'r>(in<'r> byte) -> in<'r> byte cb) {
    let leaked = cb(in x);
    return leaked;
}
public in<'a> byte ReturnOuter<region 'a>(in<'a> byte x, FnMut<region 'r>(in<'r> byte) -> in<'r> byte cb) {
    return cb(in x);
}
"""
        with raises(HoldFastError, msg="returning HR region value must fail"):
            elaborate(bad_hrtb_escape, parser.parse_source(compiled, bad_hrtb_escape, surface=True))

        # Negative: impl missing GAT associated type
        bad_missing_gat = b"""// SPDX-License-Identifier: Apache-2.0
module MissingGat;
public record BoxByte(byte V);
public interface Lending {
    type Item<region 'next>;
    public This.Item<'next> Step<region 'next>(ref<'next> This self);
}
public impl BoxByte : Lending {
    public in<'next> byte Step<region 'next>(ref<'next> BoxByte self) {
        return in self.V;
    }
}
"""
        with raises(HoldFastError, msg="impl missing GAT associated type must fail") as gat_err:
            elaborate(bad_missing_gat, parser.parse_source(compiled, bad_missing_gat, surface=True))
        ensure("associated type" in gat_err.exception.message, f"unexpected missing GAT error: {gat_err.exception.message}")

    cur_ctor = next(iter(re.findall(r"Definition (\w+_PairCursor_ctor)\b", gat_gallina)))
    cur_fst = next(iter(re.findall(r"Definition (\w+_PairCursor_First)\b", gat_gallina)))
    cur_step = next(iter(re.findall(r"Definition (\w+_PairCursor_Step)\b", gat_gallina)))
    step_fn = next(iter(re.findall(r"Definition (\w+_StepPairCursor)\b", gat_gallina)))
    mut_fn = next(iter(re.findall(r"Definition (\w+_MutateViaGat)\b", gat_gallina)))
    gat_proof = f"""
Import HoldFast_LendingIteratorGat.
Local Definition trial_b (n : nat) : holdfast_int 0 :=
  holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Theorem gat_lending_iterator_ok :
  let c := {cur_ctor} (trial_b 10) (trial_b 20) (trial_b 0) in
  let m := {mut_fn} c (trial_b 77) in
  {step_fn} c = trial_b 30 /\\
  {cur_fst} m = trial_b 77 /\\
  {cur_step} m = trial_b 1.
Proof. vm_compute. repeat split; reflexivity. Qed.
"""
    _replay_view_proof(gat_gallina, gat_proof, "LendingIteratorGat", ["gat_lending_iterator_ok"], batch=batch)

    slot_ctor = next(iter(re.findall(r"Definition (\w+_ByteSlot_ctor)\b", hrtb_gallina)))
    use_cb = next(iter(re.findall(r"Definition (\w+_UseCallbacks)\b", hrtb_gallina)))
    hrtb_proof = f"""
Import HoldFast_FnMutHrtbCallback.
Local Definition trial_b (n : nat) : holdfast_int 0 :=
  holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Theorem fnmut_hrtb_ok :
  {use_cb} ({slot_ctor} (trial_b 10) (trial_b 5)) = trial_b 26.
Proof. vm_compute. reflexivity. Qed.
"""
    _replay_view_proof(hrtb_gallina, hrtb_proof, "FnMutHrtbCallback", ["fnmut_hrtb_ok"], batch=batch)


def _shared_mut_and_ante_beat_proofs(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    fixtures = TOOLS / "tests" / "fixtures"
    shared_src = (fixtures / "shared-mut-stable-element.hf").read_bytes()
    writer = b"""
public Unit SetByte(shared ref byte target) ~> writes(target) {
    target = 9u8;
    return ();
}
"""
    interface = b"""
public interface Resettable {
    public Unit Reset(shared ref This target);
}
public impl byte : Resettable {
    public Unit Reset(shared ref byte target) {
        target = 4u8;
        return ();
    }
}
public byte ResetByte() {
    var slot = 2u8;
    byte.Reset(shared ref slot);
    return slot;
}
"""
    shared_src += writer + interface + b"""
public byte ObserveByte() {
    var slot = 2u8;
    SetByte(shared ref slot);
    return slot;
}
"""
    union_src = (fixtures / "tag-preserving-union-mut.hf").read_bytes()
    cap_src = (fixtures / "capacity-preserving-push.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        for change, replacement, reason in (
            (b"shared ref slot", b"slot", "call-site argument modifier"),
            (b"var slot", b"let slot", "immutable binding"),
            (b"byte.Reset(shared ref slot)", b"slot.Reset()", "type-qualified call"),
        ):
            bad_call = b"module BadCall;\n" + interface.replace(change, replacement)
            syntax = parser.parse_source(compiled, bad_call, surface=True)
            with raises(HoldFastError, msg="invalid shared ref interface call was accepted") as failure:
                elaborate(bad_call, syntax)
            ensure(failure.exception.kind == "type" and reason in failure.exception.message,
                   f"wrong interface loan error: {failure.exception}")
        for body, effect in ((writer.replace(b"writes(target)", b"none"), "writes"),
                             (b"public byte ReadByte(shared ref byte target) ~> none => target;", "reads")):
            bad_effect = b"module BadEffect;\n" + body
            syntax = parser.parse_source(compiled, bad_effect, surface=True)
            with raises(HoldFastError, msg="undeclared shared loan effect was accepted") as failure:
                elaborate(bad_effect, syntax)
            ensure(failure.exception.kind == "type" and f"~> {effect}" in failure.exception.message,
                   f"wrong shared loan effect error: {failure.exception}")
        shared_gallina = elaborate(shared_src, parser.parse_source(compiled, shared_src, surface=True)).gallina
        union_gallina = elaborate(union_src, parser.parse_source(compiled, union_src, surface=True)).gallina
        cap_gallina = elaborate(cap_src, parser.parse_source(compiled, cap_src, surface=True)).gallina

        # Negative: overlapping current-content fact is purged after shared ref write, while disjoint fact survives
        stale_fact = b"""// SPDX-License-Identifier: Apache-2.0
module StaleSharedFact;
public record Pair(byte First, byte Second);
public byte CheckPurged(owned Pair p)
    requires p.First == 5u8
{
    var cur = p;
    let a = shared ref cur;
    let b = shared ref cur;
    b.First = 9u8;
    assert a.First == 5u8;
    return a.First;
}
"""
        with raises(HoldFastError, msg="stale current-content fact must be purged after shared ref write"):
            elaborate(stale_fact, parser.parse_source(compiled, stale_fact, surface=True))

        # Verify disjoint field fact IS preserved across shared ref write
        disjoint_fact = b"""// SPDX-License-Identifier: Apache-2.0
module DisjointSharedFact;
public record Pair(byte First, byte Second);
public byte CheckDisjointPreserved(owned Pair p)
    requires p.Second == 4u8
{
    var cur = p;
    let a = shared ref cur;
    let b = shared ref cur;
    b.First = 9u8;
    assert cur.Second == 4u8;
    return a.First.WrappingAdd(cur.Second);
}
"""
        elaborate(disjoint_fact, parser.parse_source(compiled, disjoint_fact, surface=True))

        # Negative: dependent type index using shared-mutable value
        bad_dep = b"""// SPDX-License-Identifier: Apache-2.0
module BadSharedDepIndex;
public Nat DepLen(shared ref Nat n, Vec<byte, n> v) {
    return 0;
}
"""
        with raises(HoldFastError, msg="shared ref binding must be rejected in dependent type index"):
            elaborate(bad_dep, parser.parse_source(compiled, bad_dep, surface=True))

        # Negative: unstable shared ref write to union
        bad_unstable_union = b"""// SPDX-License-Identifier: Apache-2.0
module BadUnstableUnion;
public union U { Empty; Active(byte V); }
public Unit RetagThroughShared(owned U u) {
    var cur = u;
    let s = shared ref cur;
    s = Empty;
    return ();
}
"""
        with raises(HoldFastError, msg="unstable union write via shared ref must be rejected") as uerr:
            elaborate(bad_unstable_union, parser.parse_source(compiled, bad_unstable_union, surface=True))
        ensure("unstable-shared-mut-write" in uerr.exception.message, f"unexpected error: {uerr.exception.message}")

        # Negative: Slots.Push without LiveCount < capacity proof
        bad_push = b"""// SPDX-License-Identifier: Apache-2.0
module BadPush;
public Unit PushUnchecked(ref Slots<byte, 4> slots, byte item)
    requires slots.CanWrite
{
    slots.Push(item);
    return ();
}
"""
        with raises(HoldFastError, msg="Slots.Push without LiveCount < capacity must be rejected"):
            elaborate(bad_push, parser.parse_source(compiled, bad_push, surface=True))

    sp_ctor = next(iter(re.findall(r"Definition (\w+_StablePair_ctor)\b", shared_gallina)))
    sm_fn = next(iter(re.findall(r"Definition (\w+_SharedMutAliasUpdate)\b", shared_gallina)))
    cell_fn = next(iter(re.findall(r"Definition (\w+_CellAliasUpdate)\b", shared_gallina)))
    observe_fn = next(iter(re.findall(r"Definition (\w+_ObserveByte)\b", shared_gallina)))
    reset_fn = next(iter(re.findall(r"Definition (\w+_ResetByte)\b", shared_gallina)))
    shared_proof = f"""
Import HoldFast_SharedMutStableElement.
Local Definition trial_b (n : nat) : holdfast_int 0 :=
  holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Theorem shared_mut_observes_write_ok :
  {reset_fn} tt = trial_b 4 /\\
  {observe_fn} tt = trial_b 9 /\\
  {sm_fn} ({sp_ctor} (trial_b 3) (trial_b 4)) = trial_b 16 /\\
  {cell_fn} tt = trial_b 17.
Proof. vm_compute. repeat split; reflexivity. Qed.
"""
    _replay_view_proof(shared_gallina, shared_proof, "SharedMutStableElement", ["shared_mut_observes_write_ok"], batch=batch)

    u_vacant = next(iter(re.findall(r"Definition (\w+_Vacant)\b", union_gallina)))
    u_active = next(iter(re.findall(r"Definition (\w+_Active)\b", union_gallina)))
    u_fn = next(iter(re.findall(r"Definition (\w+_UpdateActivePayload)\b", union_gallina)))
    union_proof = f"""
Import HoldFast_TagPreservingUnionMut.
Local Definition trial_b (n : nat) : holdfast_int 0 :=
  holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Theorem tag_preserving_union_ok :
  {u_fn} ({u_active} (trial_b 7) (trial_b 2)) (trial_b 9) = trial_b 7 /\\
  {u_fn} ({u_vacant} tt) (trial_b 9) = trial_b 0.
Proof. vm_compute. repeat split; reflexivity. Qed.
"""
    _replay_view_proof(union_gallina, union_proof, "TagPreservingUnionMut", ["tag_preserving_union_ok"], batch=batch)
    ensure("holdfast_Slots_Write" in cap_gallina, "expected Slots.Push lowered to holdfast_Slots_Write")


def _carried_loop_loan(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    source = (TOOLS / "tests" / "fixtures" / "loop-mutable-cursor.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        gallina = elaborate(source, parser.parse_source(compiled, source, surface=True)).gallina
        for anchor, inserted, kind, message in (
            (b"        cursor = cursor.WrappingAdd(1u8);", b"cur.Inner = InnerBox(42u8, 71u8);",
             "type", "suspended-parent"),
            (b"        i = i + 1usize;", b"cursor = ref cur.Inner.Tag;",
             "unsupported", "rebinding enclosing borrow 'cursor' across a loop"),
        ):
            invalid = source.replace(anchor, b"        " + inserted + b"\n" + anchor)
            with raises(HoldFastError, msg="invalid carried loan reached Gallina emission") as rejected:
                elaborate(invalid, parser.parse_source(compiled, invalid, surface=True))
            line = next(number for number, text in enumerate(invalid.splitlines(), 1) if inserted in text)
            err = rejected.exception
            ensure(err.kind == kind and err.line == line and message in err.message,
                   f"unexpected carried loan rejection at {err.line}:{err.column}: {err.message}")

    [client] = re.findall(r"^Definition (holdfast_d\d+_WalkMutableCursor) :", gallina, re.MULTILINE)
    [caller] = re.findall(r"^Definition (holdfast_d\d+_WriteAfterWalk) :", gallina, re.MULTILINE)
    [outer] = re.findall(r"^Definition (holdfast_d\d+_OuterBox_ctor) :", gallina, re.MULTILINE)
    [inner] = re.findall(r"^Definition (holdfast_d\d+_InnerBox_ctor) :", gallina, re.MULTILINE)
    proof = rf"""
Import HoldFast_LoopMutableCursor.
Local Definition trial_byte n := holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Local Definition trial_steps n := holdfast_mk_int 4 (holdfast_nat_to_bits 64 n).
Local Definition trial_owner leaf tag := {outer} ({inner} (trial_byte leaf) (trial_byte tag)) (trial_byte 42).
Example carried_loop_loan_observations :
  let input := trial_owner 254 71 in
  {client} input (trial_steps 0) false = trial_byte 254 /\
  {client}_post_cur input (trial_steps 0) false = input /\
  {client} input (trial_steps 3) false = trial_byte 1 /\
  {client}_post_cur input (trial_steps 3) false = trial_owner 1 71 /\
  {client} input (trial_steps 3) true = trial_byte 255 /\
  {client}_post_cur input (trial_steps 3) true = trial_owner 255 71.
Proof. vm_compute. repeat split; reflexivity. Qed.
Example carried_loop_loan_caller_write :
  let input := trial_owner 254 71 in
  {caller}_post_cur input (trial_steps 0) false = trial_owner 254 72 /\
  {caller}_post_cur input (trial_steps 3) false = trial_owner 1 72 /\
  {caller}_post_cur input (trial_steps 3) true = trial_owner 255 72.
Proof. vm_compute. repeat split; reflexivity. Qed.
"""
    _replay_view_proof(gallina, proof, "LoopMutableCursor",
                       ["carried_loop_loan_observations", "carried_loop_loan_caller_write"], batch=batch)


def _partial_field_move_and_loop_cursor(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    _carried_loop_loan(batch=batch)
    fixtures = TOOLS / "tests" / "fixtures"
    pmove_src = (fixtures / "partial-field-move.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        pmove_gallina = elaborate(pmove_src, parser.parse_source(compiled, pmove_src, surface=True)).gallina

        bad_use_moved = b"""// SPDX-License-Identifier: Apache-2.0
module BadUseMoved;
public record SliceBox(byte Tag, byte Len);
public record PairBuffer(SliceBox Left, SliceBox Right);
public byte UseBeforeReinit(owned PairBuffer pair) {
    var cur = pair;
    let movedLeft = move cur.Left;
    return cur.Left.Tag;
}
"""
        with raises(HoldFastError, msg="using moved field before re-init must fail") as perr:
            elaborate(bad_use_moved, parser.parse_source(compiled, bad_use_moved, surface=True))
        ensure("use-after-owner-move" in perr.exception.message, f"unexpected error: {perr.exception.message}")

    sb_ctor = next(iter(re.findall(r"Definition (\w+_SliceBox_ctor)\b", pmove_gallina)))
    pb_ctor = next(iter(re.findall(r"Definition (\w+_PairBuffer_ctor)\b", pmove_gallina)))
    sb_tag = next(iter(re.findall(r"Definition (\w+_SliceBox_Tag)\b", pmove_gallina)))
    rot_fn = next(iter(re.findall(r"Definition (\w+_RotateLeftField)\b", pmove_gallina)))
    pmove_proof = f"""
Import HoldFast_PartialFieldMove.
Local Definition trial_b (n : nat) : holdfast_int 0 :=
  holdfast_mk_int 0 (holdfast_nat_to_bits 8 n).
Theorem partial_field_move_ok :
  let p := {pb_ctor} ({sb_ctor} (trial_b 11) (trial_b 3)) ({sb_ctor} (trial_b 22) (trial_b 4)) in
  {sb_tag} ({rot_fn} p (trial_b 99) (trial_b 8)) = trial_b 11.
Proof. vm_compute. reflexivity. Qed.
"""
    _replay_view_proof(pmove_gallina, pmove_proof, "PartialFieldMove", ["partial_field_move_ok"], batch=batch)


def _multi_region_variance_records_unions() -> None:
    fixtures = TOOLS / "tests" / "fixtures"
    mr_src = (fixtures / "multi-region-disambiguation.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        elaborate(mr_src, parser.parse_source(compiled, mr_src, surface=True))

        # Positive: record & union fields with region-annotated borrows
        first_class_borrows = b"""// SPDX-License-Identifier: Apache-2.0
module FirstClassBorrows;
public record ViewPair<region 'a>(in<'a> byte Left, shared ref<'a> byte Right);
public union BorrowOpt<region 'a> {
    None;
    SomeRef(ref<'a> byte Slot);
}
public byte ReadPair<region 'a>(ViewPair<'a> p) {
    return p.Left;
}
"""
        elaborate(first_class_borrows, parser.parse_source(compiled, first_class_borrows, surface=True))

        # Negative: invariant ref<'a> region mismatch across two parameters
        bad_inv = b"""// SPDX-License-Identifier: Apache-2.0
module BadInvariantRegion;
public byte TieRegions<region 'a>(ref<'a> byte x, ref<'a> byte y) {
    return x.WrappingAdd(y);
}
public byte CallMismatch<region 'x, region 'y>(ref<'x> byte a, ref<'y> byte b) {
    return TieRegions(ref a, ref b);
}
"""
        with raises(HoldFastError, msg="mismatched invariant regions must fail"):
            elaborate(bad_inv, parser.parse_source(compiled, bad_inv, surface=True))

        # Negative: missing Outlives<'a, 'b> bound for covariant return
        bad_outlives = b"""// SPDX-License-Identifier: Apache-2.0
module BadOutlives;
public in<'b> byte CoerceMissing<region 'a, region 'b>(in<'a> byte first) {
    return first;
}
"""
        with raises(HoldFastError, msg="missing Outlives<'a, 'b> must fail"):
            elaborate(bad_outlives, parser.parse_source(compiled, bad_outlives, surface=True))


def _loan_certificate_rocq_soundness_replay(*, batch: rocq_cache.BatchChecker | None = None) -> None:
    fixtures = TOOLS / "tests" / "fixtures"
    src = (fixtures / "exclusive-conditional-return.hf").read_bytes()
    with parser.cached_build(TOOLS.parent) as compiled:
        parsed = parser.parse_source(compiled, src, surface=True)
    examples: list[str] = []
    ast_root = cast("Node", cast("object", parsed["ast"]))
    for raw_decl in cast("list[Node]", ast_root["declarations"]):
        if raw_decl.get("kind") == "function":
            name_node = cast("Node", raw_decl["name"])
            fn_name = cast("str", name_node["text"])
            if fn_name not in {"PickFirstOrMutate", "WriteThroughReturnedRef"}:
                continue
            lowered = loans.lower_function(raw_decl)
            report = loans.analyze(lowered.owners, lowered.graph)
            examples.append(_BorrowMixin.build_rocq_certificate_example(f"cert_{fn_name}", report, lowered))
    ensure(len(examples) == 2, f"expected 2 certificate examples, got {len(examples)}")
    _replay_loan_certificates("\n".join(examples), "CertReplay", batch=batch)


def _replay_loan_certificates(
    proof: str, stem: str, *, batch: rocq_cache.BatchChecker | None = None,
) -> None:
    with contextlib.ExitStack() as stack:
        if batch is None:
            tp = Path(stack.enter_context(TemporaryDirectory(prefix="holdfast-loan-cert-replay-")))
        else:
            tp = batch.work_dir
            stem = batch.unique_stem(stem)
        rocq_cache.materialize_repo_units(
            TOOLS.parent, tp, ("loan_semantics.v", "loan_saturation.v", "loan_soundness.v"),
        )
        (tp / f"{stem}.v").write_text(
            "From Stdlib Require Import List ZArith Bool.\n"
            "Import ListNotations.\n"
            "Require Import loan_semantics loan_soundness.\n"
            "Import LoanSemantics LoanSoundness.\n"
            + proof,
            encoding="utf-8",
        )
        res = subprocess.run([*proofenv.rocq_command(), "-q", f"{stem}.v"], cwd=tp,
                             capture_output=True, text=True, timeout=180, check=False)
        ensure(res.returncode == 0, f"{stem}.v failed: {res.stderr}")
        if batch is not None:
            batch.register(stem)
        else:
            rocq_cache.check_kernel(tp, [stem])


def cases() -> list[Case]:
    return [
        Case("conditional view return and sibling owner writeback",
             _conditional_view_return, lane="toolchain"),
        Case("branch-specific last use of a shared Span view",
             _branch_view_last_use, lane="toolchain"),
        Case("returned view and branch-specific owner writeback at a join",
             _joined_view_return, lane="toolchain"),
        Case("conditional view origin and correlated owner writeback",
             _correlated_view_return, lane="toolchain"),
        Case("returned view and disjoint symbolic loop writeback",
             _loop_view_return, lane="toolchain"),
        Case("scoped lending and symbolic Span element writeback",
             _lending_span_iteration, lane="toolchain"),
        Case("guarded continue and exclusive Span element writeback",
             _lending_span_continue, lane="toolchain"),
        Case("scoped lending and early break exits on Span",
             _lending_span_break, lane="toolchain"),
        Case("guarded lending break skips the remaining Span iteration body",
             _lending_span_guarded_break, lane="toolchain"),
        Case("successive guarded break and continue restore the Span element on every path",
             _lending_span_mixed_exits, lane="toolchain"),
        Case("lending filtering range loop with early borrowed view return",
             _lending_filter_return, lane="toolchain"),
        Case("lending range checks return, break, and continue paths",
             _lending_range_exits, lane="toolchain"),
        Case("out initialization across early and fallthrough loop returns",
             _returning_loop_out_initialization, lane="toolchain"),
        Case("while returns check the borrowed region and preserve owner writeback",
             _returning_while_view, lane="toolchain"),
        Case("returning while checks inductive steps and restores the carried Span",
             _returning_while_span, lane="toolchain"),
        Case("simultaneous exclusive disjoint sub-slice writeback",
             _subslice_disjoint_writeback, lane="toolchain"),
        Case("same-index disjoint record fields, 2D borrows, and path-sensitive clear",
             _field_and_multidim_borrows, lane="toolchain"),
        Case("nested projection routes, last-use restoration, and Rocq writeback",
             _nested_projection_loans, lane="toolchain"),
        Case("loop-carried cursor reborrowing and conditional returned view",
             _loop_cursor_reborrow, lane="toolchain"),
        Case("higher-ranked region-polymorphic view callbacks",
             _higher_ranked_view_callback, lane="toolchain"),
        Case("two-phase receiver elaboration, evaluation order, and Rocq replay",
             _two_phase_receiver_replay, lane="toolchain"),
        Case("compound receiver field permissions, activation, and frame replay",
             _compound_receiver_view, lane="toolchain"),
        Case("exclusive conditional ref return and prophecy writeback replay",
             _exclusive_conditional_return_and_prophecy, lane="toolchain"),
        Case("GAT LendingIterator and FnMut/FnOnce HRTB callback replay",
             _lending_iterator_gat_and_hrtb, lane="toolchain"),
        Case("shared ref safe mutability, tag-preserving union, and capacity-preserving push",
             _shared_mut_and_ante_beat_proofs, lane="toolchain"),
        Case("carried loan restoration and partial field move re-initialization",
             _partial_field_move_and_loop_cursor, lane="toolchain"),
        Case("multi-region disambiguation, variance, and first-class borrowed fields",
             _multi_region_variance_records_unions, lane="toolchain"),
        Case("check_loan_certificate Rocq kernel replay for HoldFast functions",
             _loan_certificate_rocq_soundness_replay, lane="toolchain"),
    ]
