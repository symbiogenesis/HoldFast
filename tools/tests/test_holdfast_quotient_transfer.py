# SPDX-License-Identifier: Apache-2.0
"""Tests for Rocq QuotientTransfer proofs and PER/AdapTT/Trocq elaborator."""

from __future__ import annotations

import subprocess
import tempfile
from pathlib import Path

from tests.harness import TOOLS, Case, ensure
from toolchain import proofenv, rocq_cache, solver_ledger
from toolchain.quotient_transfer import (
    FunctorialCast,
    LiftedOperation,
    PolarityAnalyzer,
    QuotientDecl,
    QuotientElaborator,
    TransferWitness,
    flip_class,
)

INDEPENDENT_CASES = True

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

    compiler = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory(prefix="holdfast-quotient-") as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(
            directory,
            [("quotient_transfer.v", rocq_source.encode("utf-8"))],
            compiler=compiler,
        )
        audit_file = directory / "AuditQuotient.v"
        audit_lines = ["Require Import quotient_transfer."]
        audit_lines.extend(
            f"Print Assumptions QuotientTransfer.{name}." for name in _QUOTIENT_PROOFS
        )
        audit_file.write_text("\n".join(audit_lines) + "\n", encoding="utf-8")
        report = subprocess.run(
            [*compiler, audit_file.name],
            cwd=directory,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=True,
            timeout=180,
        )
        solver_ledger.audit(report.stdout, len(_QUOTIENT_PROOFS), "QuotientTransfer", ())
        reported_axioms = rocq_cache.check_kernel(directory, ["quotient_transfer"])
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

    compiler = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory(prefix="holdfast-quotient-emit-") as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(
            directory,
            [
                ("quotient_transfer.v", base_rocq.encode("utf-8")),
                ("emitted_mod2.v", verdict1.emitted_gallina.encode("utf-8")),
                ("emitted_bool.v", verdict2.emitted_gallina.encode("utf-8")),
            ],
            compiler=compiler,
        )
        audit_file = directory / "AuditEmittedQuotient.v"
        audit_file.write_text(
            "Require Import emitted_mod2 emitted_bool.\n"
            "Print Assumptions Quotient_Mod2.ParityNext_respectful.\n"
            "Print Assumptions Quotient_Mod2.Mod2_transfer_r2b.\n"
            "Print Assumptions Quotient_BoolId.BoolFlip_respectful.\n"
            "Print Assumptions Quotient_BoolId.BoolId_transfer_r2a.\n",
            encoding="utf-8",
        )
        report = subprocess.run(
            [*compiler, audit_file.name],
            cwd=directory,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=True,
            timeout=180,
        )
        solver_ledger.audit(report.stdout, 4, "Quotient_Emitted", ())
        reported_axioms = rocq_cache.check_kernel(
            directory, ["quotient_transfer", "emitted_mod2", "emitted_bool"]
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
    ]
