# SPDX-License-Identifier: Apache-2.0
"""Check [positions and divisors](../../examples/math-packages/helpers/v1/Bounds.hf) for all natural inputs."""

import re
import shutil
from pathlib import Path
from tempfile import TemporaryDirectory

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import packages, rocq_cache, solver_ledger
from toolchain.ast import HoldFastError

ROOT = TOOLS.parent
WORKSPACE = ROOT / "examples/math-packages"


def _bounds() -> None:
    with TemporaryDirectory() as directory:
        lock = Path(directory) / "helpers.lock"
        packages.lock_package(ROOT, WORKSPACE, "helpers", "v1", lock)
        _, _, modules = packages.checked_modules(ROOT, WORKSPACE, lock)
    gallina = modules["Math.Bounds"].gallina
    [module] = re.findall(r"^Module (HoldFastPackage_\w+)\.$", gallina, re.MULTILINE)
    exports = solver_ledger.math_exports(gallina)

    def exported(suffix: str) -> str:
        [name] = [item for item in exports if item.endswith("_" + suffix)]
        return name

    index = exported("TryIndex")
    pair = exported("ReadPair")
    nonzero = exported("TryNonZero")
    predecessor = exported("NonZero_Predecessor")
    divide = exported("Divide")
    div_rem = exported("DivRem")
    ceiling = exported("DivCeil")
    proof = rf"""Import {module}.
Fixpoint position (n : nat) (p : holdfast_Fin n) : nat :=
  match p with
  | holdfast_fzero _ => O
  | holdfast_fsucc k q => S (position k q)
  end.

Lemma index_step (n i : nat) :
  {index} (S n) (S i) =
  match {index} n i with
  | inl _ => inl tt
  | inr p => inr (holdfast_fsucc n p)
  end.
Proof. reflexivity. Qed.

Theorem index_missing (n i : nat) :
  {index} n i = inl tt <-> n <= i.
Proof.
  revert i. induction n as [|n IH]; intro i.
  - split; [intro; apply le_0_n | reflexivity].
  - destruct i as [|i].
    + split; [discriminate | intro H; inversion H].
    + rewrite index_step. specialize (IH i). destruct ({index} n i) as [[]|p].
      * split; [intro; apply le_n_S, (proj1 IH); reflexivity | reflexivity].
      * split; [discriminate | intro H; apply le_S_n, (proj2 IH) in H; discriminate].
Qed.

Theorem index_position (n i : nat) (p : holdfast_Fin n) :
  {index} n i = inr p -> position n p = i.
Proof.
  revert i p. induction n as [|n IH]; intros i p.
  - discriminate.
  - destruct i as [|i].
    + intro H. injection H as H. subst p. reflexivity.
    + rewrite index_step. destruct ({index} n i) as [u|q] eqn:E; [discriminate |].
      intro H. injection H as H. subst p. exact (f_equal S (IH i q E)).
Qed.

Theorem read_both (A B : Type) (n : nat) (xs : holdfast_Vec A n)
    (ys : holdfast_Vec B n) (p : holdfast_Fin n) :
  {pair} A B n xs ys (position n p) = inr (holdfast_At A n xs p, holdfast_At B n ys p).
Proof.
  assert (H : {index} n (position n p) = inr p).
  {{ clear xs ys. induction p as [k|k q IH]; [reflexivity |].
    cbn [position]. rewrite index_step, IH. reflexivity. }}
  unfold {pair}. rewrite H. reflexivity.
Qed.

Theorem checked_division (value d : nat) :
  match {nonzero} d with
  | inl _ => d = 0
  | inr x => d = S ({predecessor} x) /\ {divide} value x = Nat.div value d
  end.
Proof. destruct d; [reflexivity | split; reflexivity]. Qed.

From Stdlib Require Import Arith.PeanoNat Lia.

Theorem checked_div_rem (n d : nat) :
  match {nonzero} d with
  | inl _ => d = 0
  | inr x =>
    let '(q, r) := {div_rem} n x in
    q = n / d /\ r = n mod d /\ n = q * d + r /\ r < d
  end.
Proof.
  destruct d as [|k]; [reflexivity |].
  change (n / S k = n / S k /\ n mod S k = n mod S k /\
          n = n / S k * S k + n mod S k /\ n mod S k < S k).
  repeat split; [rewrite Nat.mul_comm; apply Nat.div_mod | apply Nat.mod_upper_bound]; lia.
Qed.

Theorem smallest_cover (n d groups : nat) :
  match {nonzero} d with
  | inl _ => d = 0
  | inr x => {ceiling} n x <= groups <-> n <= groups * d
  end.
Proof.
  destruct d as [|k]; [reflexivity |].
  destruct n as [|n].
  - change (0 <= groups <-> 0 <= groups * S k). lia.
  - change (S (n / S k) <= groups <-> S n <= groups * S k).
    pose proof (Nat.div_mod n (S k) ltac:(lia)).
    pose proof (Nat.mod_upper_bound n (S k) ltac:(lia)). nia.
Qed.
"""
    audited = [*exports, "index_step", "index_missing", "index_position", "read_both",
               "checked_division", "checked_div_rem", "smallest_cover"]
    proof += "".join(f"Print Assumptions {name}.\n" for name in audited)
    rocq_cache.replay_gallina("Bounds", gallina, proof, expected_reports=len(audited), audit_module=module)


def _refusals() -> None:
    with TemporaryDirectory() as directory:
        workspace = Path(directory)
        shutil.copytree(WORKSPACE / "helpers", workspace / "helpers")
        lock = workspace / "helpers.lock"
        path = workspace / "helpers/v1/Bounds.hf"
        source = path.read_bytes()
        for old, new, site in (
            (b"Vec<B, n> right", b"Vec<B, 1> right", b"At(right, index)"),
            (b"Divide(value, NonZero(k))", b"Divide(value, k)", b"Divide(value, k)"),
            (b"DivRem(17, NonZero(4)) == (3, 2)", b"DivRem(17, NonZero(4)) == (2, 3)", b"== (2, 3)"),
            (b"DivRem(15, NonZero(4))", b"DivRem(15, 5)", b"DivRem(15, 5)"),
            (b"DivCeil(17, NonZero(4)) == 4", b"DivCeil(17, NonZero(4)) == 3", b"DivCeil(17, NonZero(4)) == 3"),
            (b"DivCeil(15, NonZero(4))", b"DivCeil(15, 5)", b"DivCeil(15, 5)"),
        ):
            mutant = source.replace(old, new)
            ensure(source != mutant, f"missing mutation target {old!r}")
            path.write_bytes(mutant)
            packages.lock_package(ROOT, workspace, "helpers", "v1", lock)
            with raises(HoldFastError) as failure:
                packages.checked_modules(ROOT, workspace, lock)
            error = failure.exception
            ensure(error.kind == "type" and error.line > 0 and site in mutant.splitlines()[error.line - 1], str(error))


def cases() -> list[Case]:
    return [
        Case("checked index range, preserved position, paired reads and positive division", _bounds, lane="toolchain"),
        Case("reject mismatched vector lengths and unchecked natural divisors", _refusals, lane="toolchain"),
    ]
