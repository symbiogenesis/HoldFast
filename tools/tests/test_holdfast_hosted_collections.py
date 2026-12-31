# SPDX-License-Identifier: Apache-2.0
"""Exercise unbounded collection contracts and reject invalid lifts."""

from tests.harness import Case, ensure, raises
from toolchain import check_source, rocq_cache, solver_ledger
from toolchain.hosted_collections import (
    AnySummary,
    Contract,
    FilterCoverage,
    FoldInvariant,
    collection_proofs,
)

_SOURCE = b"""module Library;
public bool Ready(bool valid, Nat total, Nat count, Nat hits)
    => valid && total == count && total == hits;
public bool Counts(bool valid, Nat total, Nat count, Nat hits)
    => !Ready(valid, total, count, hits) || (valid && total == count && total == hits);
public bool Enabled(Nat n, bool active) => active && n == 0;
public bool Positive(Nat state) => state != 0;
public Nat Next(Nat state, Nat n, bool active) => state;
public bool Stable(Nat state, Nat n, bool active)
    => !Positive(state) || !Enabled(n, active) || Positive(Next(state, n, active));
public bool Some(bool a, bool b) => a || b;
public Nat Observe(bool found, bool skip)
{
    if (skip || !found) { return 0; }
    else { return 1; }
}
public Nat Expected(bool found, bool skip)
{
    if (found && !skip) { return 1; }
    else { return 0; }
}
public bool Trivial(bool valid, Nat total, Nat count, Nat hits) => true;
"""
_LAWS = b"""Require Import Source.
Module Facts.
Import HoldFast_Library.
Theorem Counts : forall flag n k hits, f_Counts flag n k hits = true.
Proof.
  intros. unfold f_Counts. destruct (f_Ready flag n k hits) eqn:H; [exact H | reflexivity].
Qed.
Theorem Stable : forall a n b, f_Stable a n b = true.
Proof. intros. unfold f_Stable, f_Next. destruct (f_Positive a), (f_Enabled n b); reflexivity. Qed.
Theorem Trivial : forall flag n k hits, f_Trivial flag n k hits = true.
Proof. reflexivity. Qed.
End Facts.
"""
_COVERAGE = FilterCoverage("AllKeys", "Ready", "Counts")
_INVARIANT = FoldInvariant("StableFold", "Next", "Enabled", "Positive", "Stable")
_SUMMARY = AnySummary("Search", "Some", "Observe", "Expected")


def _build(contracts: tuple[Contract, ...], source: bytes = _SOURCE) -> str:
    return collection_proofs(check_source(source), contracts, source_unit="Source",
                             property_unit="Properties", property_module="Facts", proof_module="Lifts")


def _shapes() -> None:
    for group in (
        (), (_COVERAGE, _COVERAGE), (FilterCoverage("Bad", "None", "Counts"),),
        (FilterCoverage("Bad.", "Ready", "Counts"),),
        (FoldInvariant("Bad", "Next", "Some", "Positive", "Stable"),),
        (AnySummary("Bad", "Some", "Enabled", "Expected"),),
    ):
        with raises(ValueError):
            _build(group)


def _replay() -> None:
    def replay(contracts: tuple[Contract, ...], source: bytes = _SOURCE) -> None:
        proof = _build(contracts, source)
        solver_ledger.check_kernel_profile(proof)
        axioms, _, _ = rocq_cache.verify_gallina_units(
            [("Source.v", check_source(source).translation.gallina.encode()),
             ("Properties.v", _LAWS), ("Lists.v", proof.encode())],
            audit_imports=("Lists", "Properties"),
            theorem_refs=[f"Lifts.{item.name}" for item in contracts],
            module_name="Lifts", use_cache=False,
        )
        ensure(not axioms, "list contracts imported assumptions")

    replay((_COVERAGE, _INVARIANT, _SUMMARY))
    with raises(RuntimeError) as wrong:
        replay((FilterCoverage("Unchecked", "Ready", "Trivial"),))
    ensure("Lists.v" in str(wrong.exception), "unrelated law not rejected by the collection unit")
    with raises(RuntimeError) as broken:
        replay((_SUMMARY,), _SOURCE.replace(b"a || b", b"a && b"))
    ensure("Lists.v" in str(broken.exception), "wrong transition survived induction")


def cases() -> list[Case]:
    return [
        Case("hosted collection contracts reject mismatched shapes", _shapes, lane="toolchain"),
        Case("hosted collection proofs and failed premises", _replay, lane="toolchain"),
    ]
