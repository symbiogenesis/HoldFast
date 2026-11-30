# SPDX-License-Identifier: Apache-2.0
"""Check indexed-union coverage and equality transport through Rocq."""

import re
import tempfile
from pathlib import Path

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
Print Assumptions tag_respects_arm_order.
Print Assumptions single_preserves_element.
Print Assumptions {absent}.
"""
    rocq_cache.replay_gallina(
        "IndexedUnionReplay", gallina, proof, expected_reports=5, audit_module="IndexedUnionReplay",
    )

    original = source.read_text(encoding="utf-8")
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
