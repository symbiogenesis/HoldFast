# SPDX-License-Identifier: Apache-2.0
"""Check indexed-union coverage and equality transport through Rocq."""

import re
import tempfile
from pathlib import Path
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure
from tests.test_holdfast_graded import _elaborate_command
from toolchain import rocq_cache


def _indexed_union() -> None:
    source = TOOLS / "tests" / "fixtures" / "indexed-union.hf"
    status, gallina, error = _elaborate_command(source)
    ensure(status == 0, error)
    ensure("Corelib.Init.Logic.eq_rect" in gallina and "holdfast_nat_eq_contra" in gallina,
           "indexed match omitted the transport or constructor impossibility proof")
    [empty] = re.findall(r"^Definition (\S+_Indexed_Empty) :", gallina, re.MULTILINE)
    [payload] = re.findall(r"^Definition (\S+_Indexed_Payload) :", gallina, re.MULTILINE)
    [read] = re.findall(r"^Definition (\S+_Read) :", gallina, re.MULTILINE)
    [describe] = re.findall(r"^Definition (\S+_Describe) :", gallina, re.MULTILINE)
    [read_later] = re.findall(r"^Definition (\S+_ReadLater) :", gallina, re.MULTILINE)
    [read_both] = re.findall(r"^Definition (\S+_ReadBoth) :", gallina, re.MULTILINE)
    [combine] = re.findall(r"^Definition (\S+_Combine) :", gallina, re.MULTILINE)
    [combine_equal] = re.findall(r"^Definition (\S+_CombineEqual) :", gallina, re.MULTILINE)
    [read_or_empty] = re.findall(r"^Definition (\S+_ReadOrEmpty) :", gallina, re.MULTILINE)
    [read_at_stored] = re.findall(r"^Definition (\S+_ReadAtStored) :", gallina, re.MULTILINE)
    [read_from_sibling] = re.findall(r"^Definition (\S+_ReadFromSibling) :", gallina, re.MULTILINE)
    [read_at_empty] = re.findall(r"^Definition (\S+_ReadAtEmpty) :", gallina, re.MULTILINE)
    [empty_transport_reduces] = re.findall(r"^Definition (\S+_EmptyTransportReduces) :", gallina, re.MULTILINE)
    [tag] = re.findall(r"^Definition (\S+_Tag) :", gallina, re.MULTILINE)
    [element] = re.findall(r"^Definition (\S+_Single_Element) :", gallina, re.MULTILINE)
    [get] = re.findall(r"^Definition (\S+_Get) :", gallina, re.MULTILINE)
    [absent] = re.findall(r"^Definition (\S+_Absent) :", gallina, re.MULTILINE)
    proof = f"""
Import HoldFast_IndexedUnion.

Theorem read_preserves_payload : forall n (values : holdfast_Vec nat n) priority,
  @{read} n (@{payload} n values priority) = values.
Proof. intros n values []; reflexivity. Qed.

Theorem describe_preserves_payload_and_marker : forall n (values : holdfast_Vec nat n) priority,
  let result := @{describe} n (@{payload} n values priority) in
  fst result = values /\\ holdfast_int_to_nat 0 (snd result) = 7%nat.
Proof. intros n values []; split; reflexivity. Qed.

Theorem returned_callback_preserves_payload : forall n (values : holdfast_Vec nat n) priority prefer,
  @{read_later} n (@{payload} n values priority) prefer = values.
Proof. intros n values priority []; reflexivity. Qed.

Theorem nested_match_preserves_both_payloads : forall n m (left : holdfast_Vec nat n) (right : holdfast_Vec nat m),
  @{read_both} n m (@{payload} n left true) (@{payload} m right false) = (left, right).
Proof. reflexivity. Qed.

Theorem nested_match_composes_index_transports : forall n m
  (left : holdfast_Vec nat n) (right : holdfast_Vec nat m)
  (join : forall x y, holdfast_Vec nat x -> holdfast_Vec nat y -> holdfast_Vec nat (x + y)),
  @{combine} n m (@{payload} n left true) (@{payload} m right false) join = join n m left right.
Proof. reflexivity. Qed.

Theorem nested_match_transports_both_indices_to_the_same_index : forall n
  (left right : holdfast_Vec nat n)
  (join : forall x y, holdfast_Vec nat x -> holdfast_Vec nat y -> holdfast_Vec nat (x + y)),
  @{combine_equal} n (@{payload} n left true) (@{payload} n right false) join = join n n left right.
Proof. reflexivity. Qed.

Theorem empty_branch_refines_the_index : forall (fallback : holdfast_Vec nat O),
  @{read_or_empty} O (@{empty} tt) fallback false = @holdfast_VNil nat tt.
Proof. reflexivity. Qed.

Theorem payload_branch_transports_an_outer_value_into_the_constructor_index : forall n
  (values fallback : holdfast_Vec nat n) priority
  (select : forall x, holdfast_Vec nat x -> holdfast_Vec nat x -> holdfast_Vec nat x),
  @{read_at_stored} n (@{payload} n values priority) fallback select = select n fallback values.
Proof. reflexivity. Qed.

Theorem nested_match_transports_between_constructor_indices : forall n
  (left right : holdfast_Vec nat n)
  (select : forall x, holdfast_Vec nat x -> holdfast_Vec nat x -> holdfast_Vec nat x),
  @{read_from_sibling} n (@{payload} n left true) (@{payload} n right false) select = select n left right.
Proof. reflexivity. Qed.

Theorem empty_branch_transports_an_outer_value_to_zero : forall
  (fallback : holdfast_Vec nat O) (on_empty : holdfast_Vec nat O -> holdfast_Vec nat O),
  @{read_at_empty} O (@{empty} tt) fallback on_empty = on_empty fallback.
Proof. reflexivity. Qed.

Theorem tag_respects_arm_order : forall n (values : holdfast_Vec nat n),
  @{tag} O (@{empty} tt) = 0%nat /\\
  @{tag} (S n) (@{payload} n values true) = 1%nat /\\
  @{tag} (S n) (@{payload} n values false) = 2%nat.
Proof. intros n values. repeat split; reflexivity. Qed.

Theorem single_preserves_element : forall n (value : nat),
  @{get} nat n (@{element} nat n value) = value.
Proof. reflexivity. Qed.

Print Assumptions read_preserves_payload.
Print Assumptions describe_preserves_payload_and_marker.
Print Assumptions returned_callback_preserves_payload.
Print Assumptions nested_match_preserves_both_payloads.
Print Assumptions nested_match_composes_index_transports.
Print Assumptions nested_match_transports_both_indices_to_the_same_index.
Print Assumptions empty_branch_refines_the_index.
Print Assumptions payload_branch_transports_an_outer_value_into_the_constructor_index.
Print Assumptions nested_match_transports_between_constructor_indices.
Print Assumptions empty_branch_transports_an_outer_value_to_zero.
Print Assumptions {empty_transport_reduces}.
Print Assumptions tag_respects_arm_order.
Print Assumptions single_preserves_element.
Print Assumptions {absent}.
"""
    rocq_cache.replay_gallina(
        "IndexedUnionReplay", gallina, proof, expected_reports=14, audit_module="IndexedUnionReplay",
    )

    original = source.read_text(encoding="utf-8")
    combine_line = next(number for number, line in enumerate(original.splitlines(), 1)
                        if "=> combine(leftLength" in line)
    with patch("toolchain.elaborate_patterns.MAX_INDEX_TRANSPORT_TYPES", 1):
        status, output, error = _elaborate_command(source)
    ensure(status == 1 and not output and f"{source.name}:{combine_line}:" in error
           and "indexed match transport search budget exhausted" in error, error)

    with tempfile.TemporaryDirectory(prefix="holdfast-indexed-union-") as temporary:
        candidate = Path(temporary) / source.name
        for before, after, message in (
            ("        Empty => 0,\n", "", "missing 'Empty' (index remains possible)"),
            ("        Payload(stored, values, false) => values,\n", "", "non-exhaustive match"),
            ("        Payload(stored, values, false) => values,\n",
             "        Payload(stored, values, false) => values,\n        Empty => VNil<Nat>,\n",
             "constructor indices are disjoint"),
            ("as whole : Vec<Nat, n>", "as whole : Vec<Nat, (Succ(n))>", "dependent indices"),
            ("=> Keep(values),", "=> Keep(VCons(0, values)),", "dependent indices"),
            ("else values,", "else VCons(0, values),", "dependent indices"),
            ("(Keep(leftValues), Keep(rightValues))", "(Keep(rightValues), Keep(rightValues))", "dependent indices"),
            ("definition Vec<Nat, (n + m)> Combine", "definition Vec<Nat, (n + n)> Combine", "dependent indices"),
            ("Payload(stored, values, _) => fallback,",
             "Payload(stored, values, _) => VNil<Nat>(),", "dependent indices"),
            ("=> select(stored, fallback, values),", "=> select(Succ(stored), fallback, values),", "dependent indices"),
            ("=> fallback,\n    };\n\nlemma EmptyTransportReduces",
             "=> onEmpty(fallback),\n    };\n\nlemma EmptyTransportReduces", "dependent indices"),
            ("(Keep(values), 7)", "(Keep(values), 256)", "out of range for 'u8'"),
            ("Single<T, 0> input", "Single<T, 1> input", "non-exhaustive indexed match: missing 'Element'"),
        ):
            candidate.write_text(original.replace(before, after, 1), encoding="utf-8")
            status, output, error = _elaborate_command(candidate)
            ensure(status == 1 and not output and message in error, error)
        candidate.write_text(original + "\nNat Runtime(Indexed<0> input) => 0;\n", encoding="utf-8")
        status, output, error = _elaborate_command(candidate)
        ensure(status == 1 and not output and "indexed union in the mathematical fragment" in error, error)


def cases() -> list[Case]:
    return [Case("indexed unions replay impossible arms and predecessor-index transport", _indexed_union, lane="toolchain")]
