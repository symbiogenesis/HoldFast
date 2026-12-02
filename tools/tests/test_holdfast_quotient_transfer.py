# SPDX-License-Identifier: Apache-2.0
"""Tests for Rocq QuotientTransfer proofs, PER/AdapTT/Trocq elaborator, and surface lowering."""

from __future__ import annotations

from typing import cast

from tests.harness import TOOLS, Case, ensure
from toolchain import quotient_transfer, rocq_cache, solver_ledger
from toolchain.quotient_transfer import (
    FunctorialCast,
    LiftedOperation,
    PolarityAnalyzer,
    QuotientDecl,
    QuotientElaborator,
    TransferWitness,
    check_quotient_surface,
    flip_class,
    lower_surface_quotient_module,
)

INDEPENDENT_CASES = True
ROOT = TOOLS.parent

_QUOTIENT_PROOFS = (
    "qmap_respects",
    "non_respectful_mod_refused",
    "cast_id_left",
    "cast_comp_assoc",
    "flip_involutive_sym",
    "transfer_prop_r2a",
    "transfer_prop_r2b",
    "transfer_equiv_r4",
    "wrapped_nat_transfer_example",
)


def _rocq_quotient_transfer_proofs() -> None:
    rocq_source = (TOOLS / "rocq" / "quotient_transfer.v").read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_source)
    ensure(not solver_ledger.ledger(rocq_source), "quotient_transfer.v must declare zero axioms")
    reported_axioms, _, _ = rocq_cache.verify_gallina_units(
        [("quotient_transfer.v", rocq_source.encode("utf-8"))],
        audit_imports=("quotient_transfer",),
        theorem_refs=[f"QuotientTransfer.{name}" for name in _QUOTIENT_PROOFS],
        module_name="QuotientTransfer",
        audit_filename="AuditQuotient.v",
        prefix="holdfast-quotient-",
    )
    ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _elaborated_quotient_rocq_replay() -> None:
    elab = QuotientElaborator()
    verdict1 = elab.check_quotient_and_transfer(
        quotient=QuotientDecl("Mod2", "nat", "mod2_eq", sym_proved=True, trans_proved=True),
        operations=(LiftedOperation("ParityNext", "Mod2", "Mod2", respects_eq_proved=True),),
        witness=TransferWitness("nat", "Mod2", "mod2_rel", "R4"),
        polarity="covariant",
        needs_eq=True,
    )
    verdict2 = elab.check_quotient_and_transfer(
        quotient=QuotientDecl("BoolId", "bool", "bool_eq", sym_proved=True, trans_proved=True),
        operations=(LiftedOperation("BoolFlip", "BoolId", "BoolId", respects_eq_proved=True),),
        witness=TransferWitness("bool", "BoolId", "bool_rel", "R2a"),
        polarity="contravariant",
        needs_eq=False,
    )
    ensure(verdict1.accepted and bool(verdict1.emitted_gallina), "expected valid Mod2 quotient Gallina")
    ensure(verdict2.accepted and bool(verdict2.emitted_gallina), "expected valid BoolId quotient Gallina")
    ensure(verdict1.emitted_gallina != verdict2.emitted_gallina, "distinct quotients must emit distinct Gallina")
    base_rocq = (TOOLS / "rocq" / "quotient_transfer.v").read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(verdict1.emitted_gallina)
    solver_ledger.check_kernel_profile(verdict2.emitted_gallina)
    ensure(not solver_ledger.ledger(verdict1.emitted_gallina), "emitted quotient 1 must declare zero axioms")
    ensure(not solver_ledger.ledger(verdict2.emitted_gallina), "emitted quotient 2 must declare zero axioms")

    reported_axioms, _, _ = rocq_cache.verify_gallina_units(
        [
            ("quotient_transfer.v", base_rocq.encode("utf-8")),
            ("emitted_mod2.v", verdict1.emitted_gallina.encode("utf-8")),
            ("emitted_bool.v", verdict2.emitted_gallina.encode("utf-8")),
        ],
        audit_imports=("emitted_mod2", "emitted_bool"),
        theorem_refs=(
            "Quotient_Mod2.ParityNext_respectful",
            "Quotient_Mod2.Mod2_transfer_r2b",
            "Quotient_BoolId.BoolFlip_respectful",
            "Quotient_BoolId.BoolId_transfer_r2a",
        ),
        module_name="Quotient_Emitted",
        audit_filename="AuditEmittedQuotient.v",
        prefix="holdfast-quotient-emit-",
    )
    ensure(not reported_axioms, f"rocqchk reported axioms on emitted quotients: {reported_axioms}")


def _polarity_cast_and_refusals() -> None:
    pa = PolarityAnalyzer()
    ensure(pa.required_class(polarity="covariant") == "R2b", "covariant needs R2b")
    ensure(pa.required_class(polarity="contravariant") == "R2a", "contravariant needs R2a")
    ensure(pa.required_class(polarity="covariant", needs_eq=True) == "R4", "equality needs R4")
    ensure(flip_class("R2a") == "R2b" and flip_class("R2b") == "R2a", "polarity flip broken")

    c1 = FunctorialCast("Bytes", "PacketView", "parse_view", True)
    c2 = FunctorialCast("PacketView", "Header", "extract_header", True)
    composed = c1.compose(c2)
    ensure(
        composed.source_type == "Bytes" and composed.target_type == "Header" and composed.invariant_preserved,
        "AdapTT cast composition failed",
    )

    elab = QuotientElaborator()
    bad_resp = elab.check_quotient_and_transfer(
        quotient=QuotientDecl("Mod2", "nat", "mod2_eq", sym_proved=True, trans_proved=True),
        operations=(LiftedOperation("ExposeRaw", "Mod2", "nat", respects_eq_proved=False),),
        witness=TransferWitness("nat", "Mod2", "mod2_rel", "R4"),
    )
    ensure(not bad_resp.accepted and "Respectful unproved" in bad_resp.errors[0], "unrespectful op allowed")

    bad_trocq = elab.check_quotient_and_transfer(
        quotient=QuotientDecl("Mod2", "nat", "mod2_eq", sym_proved=True, trans_proved=True),
        operations=(),
        witness=TransferWitness("nat", "Mod2", "mod2_rel", "R1"),
        polarity="contravariant",
    )
    ensure(not bad_trocq.accepted and "below required R2a" in bad_trocq.errors[0], "insufficient R1 allowed")


def _surface_hf_lowering_positive_and_rocq_replay() -> None:
    src_mod2_r4 = b"""module Quotient.Mod2;

public record QuotientMod2(Nat Rep)
{
    public definition bool Mod2Eq(Nat a, Nat b) => (a % 2) == (b % 2);
    public lemma Sym(Nat a, Nat b)
        requires Mod2Eq(a, b)
        ensures Mod2Eq(b, a)
        proof { assert Mod2Eq(b, a); }
    public lemma Trans(Nat a, Nat b, Nat c)
        requires Mod2Eq(a, b)
        requires Mod2Eq(b, c)
        ensures Mod2Eq(a, c)
        proof { assert Mod2Eq(a, c); }
}

public definition Nat ParityNext(Nat x) => x + 1;

public lemma ParityNextRespectful(Nat x, Nat y)
    requires Mod2Eq(x, y)
    ensures Mod2Eq(ParityNext(x), ParityNext(y))
    proof { assert Mod2Eq(ParityNext(x), ParityNext(y)); }

public record RepCastBytesToView(Bytes Src, PacketView Dst)
    invariant true;

public record RepCastViewToHeader(PacketView Src, Header Dst)
    invariant true;

public record TrocqTransferMod2(Nat Source, Mod2 Target, R4 Witness, Covariant Polarity, NeedsEq Eq);
"""
    res_r4 = lower_surface_quotient_module(ROOT, src_mod2_r4, replay_rocq=True)
    ensure(res_r4["accepted"] is True, f"Mod2 R4 surface lowering failed: {res_r4['errors']}")
    ensure(res_r4["rocq_replayed"] is True and res_r4["zero_axioms"] is True, f"R4 Rocq audit failed: {res_r4}")
    ensure(res_r4["required_class"] == "R4", f"expected R4 requirement: {res_r4}")
    composed = cast("dict[str, object]", res_r4["composed_cast"])
    ensure(
        composed["source_type"] == "Bytes"
        and composed["target_type"] == "Header"
        and composed["invariant_preserved"] is True,
        f"unexpected composed cast: {composed}",
    )
    audited = cast("list[str]", res_r4["audited_theorems"])
    for req_thm in (
        "Quotient_Mod2.ParityNext_respectful",
        "Quotient_Mod2.composed_cast_preserves_inv",
        "Quotient_Mod2.Mod2_transfer_r2b",
        "Quotient_Mod2.Mod2_transfer_r4",
    ):
        ensure(req_thm in audited, f"missing audited theorem {req_thm}: {audited}")

    src_mod2_r2b = src_mod2_r4.replace(
        b"TrocqTransferMod2(Nat Source, Mod2 Target, R4 Witness, Covariant Polarity, NeedsEq Eq);",
        b"TrocqTransferMod2(Nat Source, Mod2 Target, R2b Witness, Covariant Polarity, NoEq Eq);",
    )
    res_r2b = check_quotient_surface(ROOT, src_mod2_r2b, replay_rocq=True)
    ensure(res_r2b["accepted"] is True and res_r2b["zero_axioms"] is True, f"R2b lowering failed: {res_r2b}")
    ensure(res_r2b["required_class"] == "R2b", f"expected R2b requirement: {res_r2b}")

    src_bool_r2a = b"""module Quotient.BoolId;

public record QuotientBoolId(bool Rep)
{
    public definition bool BoolEq(bool a, bool b) => a == b;
    public lemma Sym(bool a, bool b)
        requires BoolEq(a, b)
        ensures BoolEq(b, a)
        proof { assert BoolEq(b, a); }
    public lemma Trans(bool a, bool b, bool c)
        requires BoolEq(a, b)
        requires BoolEq(b, c)
        ensures BoolEq(a, c)
        proof { assert BoolEq(a, c); }
}

public definition bool BoolFlip(bool x) => !x;

public lemma BoolFlipRespectful(bool x, bool y)
    requires BoolEq(x, y)
    ensures BoolEq(BoolFlip(x), BoolFlip(y))
    proof { assert BoolEq(BoolFlip(x), BoolFlip(y)); }

public record TrocqTransferBoolId(bool Source, BoolId Target, R2a Witness, Contravariant Polarity, NoEq Eq);
"""
    res_r2a = lower_surface_quotient_module(ROOT, src_bool_r2a, replay_rocq=True)
    ensure(res_r2a["accepted"] is True and res_r2a["zero_axioms"] is True, f"R2a lowering failed: {res_r2a}")
    ensure(res_r2a["required_class"] == "R2a", f"expected R2a requirement: {res_r2a}")
    ensure(
        "Quotient_BoolId.BoolId_transfer_r2a" in cast("list[str]", res_r2a["audited_theorems"]),
        f"missing R2a theorem in {res_r2a['audited_theorems']}",
    )


def _surface_hf_lowering_negative_controls() -> None:
    # 1. Non-respectful operation (Respectful lemma unproved)
    bad_op = b"""module Quotient.BadOp;

public record QuotientMod2(Nat Rep)
{
    public definition bool Mod2Eq(Nat a, Nat b) => (a % 2) == (b % 2);
    public lemma Sym(Nat a, Nat b)
        requires Mod2Eq(a, b)
        ensures Mod2Eq(b, a)
        proof { assert Mod2Eq(b, a); }
    public lemma Trans(Nat a, Nat b, Nat c)
        requires Mod2Eq(a, b)
        requires Mod2Eq(b, c)
        ensures Mod2Eq(a, c)
        proof { assert Mod2Eq(a, c); }
}

public definition Nat ExposeRaw(Nat x) => x;
public lemma ExposeRawRespectful(Nat x, Nat y)
    requires Mod2Eq(x, y)
    ensures ExposeRaw(x) == ExposeRaw(y);

public record TrocqTransferMod2(Nat Source, Mod2 Target, R4 Witness, Covariant Polarity, NeedsEq Eq);
"""
    res_bad_op = lower_surface_quotient_module(ROOT, bad_op, replay_rocq=False)
    errs_bad_op = cast("list[str]", res_bad_op["errors"])
    ensure(
        res_bad_op["accepted"] is False and any("Respectful unproved" in e for e in errs_bad_op),
        f"unrespectful surface op must be refused: {res_bad_op}",
    )

    # 2. Unproved symmetry and transitivity
    bad_per = b"""module Quotient.BadPER;

public record QuotientMod2(Nat Rep)
{
    public definition bool Mod2Eq(Nat a, Nat b) => (a % 2) == (b % 2);
    public lemma Sym(Nat a, Nat b)
        requires Mod2Eq(a, b)
        ensures Mod2Eq(b, a);
    public lemma Trans(Nat a, Nat b, Nat c)
        requires Mod2Eq(a, b)
        requires Mod2Eq(b, c)
        ensures Mod2Eq(a, c);
}

public record TrocqTransferMod2(Nat Source, Mod2 Target, R2b Witness, Covariant Polarity, NoEq Eq);
"""
    res_bad_per = lower_surface_quotient_module(ROOT, bad_per, replay_rocq=False)
    errs_bad_per = cast("list[str]", res_bad_per["errors"])
    ensure(res_bad_per["accepted"] is False, "unproved PER must be refused")
    ensure(any("symmetry obligation unproved" in e for e in errs_bad_per), f"missing sym error: {errs_bad_per}")
    ensure(any("transitivity obligation unproved" in e for e in errs_bad_per), f"missing trans error: {errs_bad_per}")

    # 3. Insufficient Trocq witness class (R1 for Contravariant R2a)
    bad_witness = b"""module Quotient.BadWitness;

public record QuotientMod2(Nat Rep)
{
    public definition bool Mod2Eq(Nat a, Nat b) => (a % 2) == (b % 2);
    public lemma Sym(Nat a, Nat b)
        requires Mod2Eq(a, b)
        ensures Mod2Eq(b, a)
        proof { assert Mod2Eq(b, a); }
    public lemma Trans(Nat a, Nat b, Nat c)
        requires Mod2Eq(a, b)
        requires Mod2Eq(b, c)
        ensures Mod2Eq(a, c)
        proof { assert Mod2Eq(a, c); }
}

public record TrocqTransferMod2(Nat Source, Mod2 Target, R1 Witness, Contravariant Polarity, NoEq Eq);
"""
    res_bad_wit = lower_surface_quotient_module(ROOT, bad_witness, replay_rocq=False)
    errs_bad_wit = cast("list[str]", res_bad_wit["errors"])
    ensure(
        res_bad_wit["accepted"] is False and any("below required R2a" in e for e in errs_bad_wit),
        f"insufficient R1 witness must be refused: {res_bad_wit}",
    )

    # 4. Incompatible RepCast composition (Bytes -> PacketView, OtherView -> Header)
    bad_cast = b"""module Quotient.BadCast;

public record QuotientMod2(Nat Rep)
{
    public definition bool Mod2Eq(Nat a, Nat b) => (a % 2) == (b % 2);
    public lemma Sym(Nat a, Nat b)
        requires Mod2Eq(a, b)
        ensures Mod2Eq(b, a)
        proof { assert Mod2Eq(b, a); }
    public lemma Trans(Nat a, Nat b, Nat c)
        requires Mod2Eq(a, b)
        requires Mod2Eq(b, c)
        ensures Mod2Eq(a, c)
        proof { assert Mod2Eq(a, c); }
}

public record RepCastBytesToView(Bytes Src, PacketView Dst)
    invariant true;

public record RepCastWrongSource(OtherView Src, Header Dst)
    invariant true;

public record TrocqTransferMod2(Nat Source, Mod2 Target, R2b Witness, Covariant Polarity, NoEq Eq);
"""
    res_bad_cast = lower_surface_quotient_module(ROOT, bad_cast, replay_rocq=False)
    errs_bad_cast = cast("list[str]", res_bad_cast["errors"])
    ensure(
        res_bad_cast["accepted"] is False
        and any("incompatible FunctorialCast composition" in e for e in errs_bad_cast),
        f"incompatible RepCast composition must be refused: {res_bad_cast}",
    )

    # 5. run_spec surface_source wrapper
    spec_res = quotient_transfer.run_spec(
        ROOT,
        {"surface_source": bad_cast.decode("utf-8")},
        replay_rocq=False,
    )
    ensure(spec_res["accepted"] is False, "run_spec surface wrapper must propagate refusal")


def cases() -> list[Case]:
    return [
        Case(
            "Rocq QuotientTransfer proofs under minimal CIC and rocqchk",
            _rocq_quotient_transfer_proofs,
            lane="toolchain",
        ),
        Case(
            "end-to-end emitted quotient Gallina kernel replay",
            _elaborated_quotient_rocq_replay,
            lane="toolchain",
        ),
        Case(
            "Trocq polarity selection, AdapTT casts, and respectfulness refusals",
            _polarity_cast_and_refusals,
        ),
        Case(
            "surface .hf PER quotient, RepCast composition, and R2a/R2b/R4 lowering in Rocq",
            _surface_hf_lowering_positive_and_rocq_replay,
            lane="toolchain",
        ),
        Case(
            "surface .hf quotient/cast/transfer negative controls",
            _surface_hf_lowering_negative_controls,
            lane="toolchain",
        ),
    ]
