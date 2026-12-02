# SPDX-License-Identifier: Apache-2.0
"""Replay exact and bounded modal and dependent-pair elimination in Rocq."""

import contextlib
import hashlib
import io
import json
import subprocess
import tempfile
from pathlib import Path
from typing import Any

from tests.graded_certificate import verify_source_certificate
from tests.harness import TOOLS, Case, ensure
from toolchain import proofenv, rocq_cache, solver_ledger
from toolchain.cli.holdfast_parser import main as parser_main

INDEPENDENT_CASES = True

_AUDITED = (
    "instantiate_extent_typed",
    "uses_join_demand",
    "branch_demand_sound",
    "infer_modal_sound",
    "check_modal_sound",
    "presence_allowsb_sound",
    "check_sound",
    "checked_let_box_demands",
    "bounded_check_sound",
    "presence_check_sound",
    "bounded_checked_let_box_demands",
    "checked_let_indexed_demands",
    "bounded_checked_let_indexed_demands",
    "promotion_scales_term_demand",
    "dependent_elimination_of_abstract_box",
    "dependent_elimination_of_promoted_box",
    "bounded_elimination_keeps_exact_type_use",
    "reject_exact_underuse",
    "reject_bounded_overuse",
    "zero_use_keeps_logical_motive",
    "reject_wrong_exact_box_grade",
    "reject_wrong_motive_specialization",
    "reject_bypassing_open",
    "reject_computing_with_zero_use_payload",
    "box_interface_application",
    "reject_mismatched_box_grade_application",
    "promote_and_open_nested_box",
    "promote_and_open_vector_box",
    "exact_if_requires_matching_branches",
    "bounded_if_joins_branches_with_max",
    "match_sum_exact_and_bounded",
    "let_nat_value_substitutes_index",
    "presence_domain_checks_and_rejects",
)
_SUPPORT = ("graded_pure.v", "graded_domains.v", "graded_modal.v")


def _replay() -> None:
    compile_unit = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory(prefix="holdfast-graded-modal-") as temporary:
        directory = Path(temporary)
        rocq_cache.materialize_repo_units(TOOLS.parent, directory, _SUPPORT, compiler=compile_unit)
        audit = directory / "ModalAudit.v"
        audit.write_text("Require Import graded_modal.\n" + "".join(
            f"Print Assumptions GradedModal.{name}.\n" for name in _AUDITED), encoding="utf-8")
        report = subprocess.run([*compile_unit, audit.name], cwd=directory, capture_output=True,
                                text=True, encoding="utf-8", check=True, timeout=180)
        solver_ledger.audit(report.stdout, len(_AUDITED), "GradedModal", ())
        rocq_cache.check_kernel(directory, ["graded_modal"])


def _source_command(path: Path, declaration: str, *options: str) -> tuple[int, str, str]:
    output, error = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(output), contextlib.redirect_stderr(error):
        status = parser_main(["check-grades", str(path), declaration, *options])
    return status, output.getvalue(), error.getvalue()


def _source_replay() -> None:
    source = TOOLS / "tests" / "fixtures" / "graded-modal.hf"
    raw = source.read_bytes()
    for declaration, name, computation, type_use in (
        ("OpenTwo", "packed", 1, 2),
        ("PromoteAndOpen", "n", 4, 8),
        ("OpenZero", "packed", 1, 2),
    ):
        status, output, error = _source_command(source, declaration)
        ensure(status == 0, error)
        result = json.loads(output)
        ensure(result["source_sha256"] == hashlib.sha256(raw).hexdigest() and result["dependencies"] == ["Box"],
               "modal replay lost its source bytes or record dependency")
        [binder] = result["binders"]
        ensure(binder["name"] == name and binder["computation"] == computation and binder["type"] == type_use,
               f"wrong modal demands for {declaration}")
        ensure(result["result_type_uses"] == [{"name": name, "uses": type_use, "span": binder["span"]}],
               f"wrong modal result dependencies for {declaration}")

    status, output, error = _source_command(source, "KeepShape")
    ensure(status == 0, error)
    result = json.loads(output)
    packed, values = result["binders"]
    row = [{"name": "packed", "uses": 1, "span": packed["span"]}]
    ensure(packed["computation"] == 0 and packed["type"] == 2 and values["computation"] == 1,
           "wrong modal telescope usage")
    ensure(values["annotation_type_uses"] == row and result["result_type_uses"] == row,
           "modal telescope did not retain the annotation and result rows")

    with tempfile.TemporaryDirectory(prefix="holdfast-graded-modal-controls-") as temporary:
        directory = Path(temporary)
        changed = directory / source.name
        for declaration, original, replacement, failure in (
            ("OpenTwo", b"Box(n) => (n + n,", b"Box(n) => (n,", ": grade: "),
            ("OpenTwo", b"Box<Nat, 2>(n).Value", b"Box<Nat, 1>(n).Value", ": grade: "),
            ("OpenZero", b"Box<Nat, 0>(n).Value", b"n", ": grade: "),
            ("OpenTwo", b"T Value @ q", b"T Value @ NatExact(1)", ": unsupported: "),
        ):
            ensure(raw.count(original) == 1, f"modal control does not identify one occurrence: {original!r}")
            changed.write_bytes(raw.replace(original, replacement))
            status, output, error = _source_command(changed, declaration)
            ensure(status == 1 and not output and failure in error, error)

        verify_source_certificate(directory, result["kernel_sha256"], result["gallina"],
                                  "source_check_core_sound")


def _bounded_source_replay() -> None:
    source = TOOLS / "tests" / "fixtures" / "graded-modal-bounded.hf"
    raw = source.read_bytes()
    options = ("--domain", "NatBound")
    status, output, error = _source_command(source, "OpenBounded", *options)
    ensure(status == 0, error)
    result = json.loads(output)
    ensure(result["domain"] == "NatBound" and result["dependencies"] == ["Box"]
           and result["source_sha256"] == hashlib.sha256(raw).hexdigest(),
           "bounded modal replay lost its domain, dependency or source bytes")
    [packed] = result["binders"]
    ensure(packed["name"] == "packed" and packed["computation"] == 1 and packed["type"] == 2,
           "bounded modal replay failed to separate computation demand from type use")
    ensure(result["result_type_uses"] == [{"name": "packed", "uses": 2, "span": packed["span"]}],
           "bounded match lost the scrutinee's exact type-demand row")

    status, output, error = _source_command(source, "PromoteBounded", *options)
    ensure(status == 0, error)
    promoted = json.loads(output)
    [n] = promoted["binders"]
    ensure(n["name"] == "n" and n["computation"] == 6 and n["type"] == 12,
           "bounded promotion and the dependent motive did not scale their separate rows")

    with tempfile.TemporaryDirectory(prefix="holdfast-bounded-modal-controls-") as temporary:
        directory = Path(temporary)
        changed = directory / source.name
        for original, replacement, failure in (
            (b"Box(n) => (n + n,", b"Box(n) => (n + n + n + n,", ": grade: "),
            (b"Box<Nat, 3>(n).Value", b"Box<Nat, 2>(n).Value", ": grade: "),
            (b"packed @ NatBound(2)", b"packed @ NatBound(0)", ": grade: "),
            (b"values @ NatBound(2)", b"values @ NatBound(0)", ": grade: "),
            (b"grade q : NatBound", b"grade q : NatExact", ": unsupported: "),
        ):
            ensure(original in raw, f"bounded modal control is absent: {original!r}")
            changed.write_bytes(raw.replace(original, replacement))
            status, output, error = _source_command(changed, "OpenBounded", *options)
            ensure(status == 1 and not output and failure in error, error)

        changed.write_bytes(raw.replace(b"NatBound(2)", b"NatExact(1)").replace(b"NatBound", b"NatExact"))
        status, output, error = _source_command(changed, "OpenBounded", "--domain", "NatExact")
        ensure(status == 1 and not output and "fails exact computation demand" in error, error)

        verify_source_certificate(directory, result["kernel_sha256"], result["gallina"],
                                  "source_check_core_sub_sound")


def _dependent_pair_source_replay() -> None:
    source = TOOLS / "tests" / "fixtures" / "graded-dependent-pair.hf"
    raw = source.read_bytes()
    for declaration, domain in (("OpenIndexed", "NatExact"), ("OpenBounded", "NatBound")):
        status, output, error = _source_command(source, declaration, "--domain", domain)
        ensure(status == 0, error)
        result = json.loads(output)
        ensure(result["domain"] == domain and result["dependencies"] == ["Indexed"]
               and result["source_sha256"] == hashlib.sha256(raw).hexdigest(),
               "dependent pair replay lost its domain, record or source identity")
        [packed] = result["binders"]
        ensure(packed["name"] == "packed" and packed["computation"] == packed["type"] == 2,
               "incorrect pair demand after tensor elimination")
        ensure(result["result_type_uses"] == [{"name": "packed", "uses": 2, "span": packed["span"]}],
               "the motive's type demand did not reach the named pair")

    status, output, error = _source_command(source, "BuildAndOpen")
    ensure(status == 0, error)
    result = json.loads(output)
    n, payload = result["binders"]
    ensure(n["name"] == "n" and n["computation"] == 0 and n["type"] == 6
           and payload["name"] == "payload" and payload["computation"] == 0 and payload["type"] == 2,
           "record fields used in a type leaked into computation demand")
    ensure(payload["annotation_type_uses"] == [{"name": "n", "uses": 2, "span": n["span"]}]
           and result["result_type_uses"] == [{"name": "n", "uses": 4, "span": n["span"]}],
           "dependent pair specialization lost a constructed field or annotation demand")

    with tempfile.TemporaryDirectory(prefix="holdfast-dependent-pair-controls-") as temporary:
        directory = Path(temporary)
        changed = directory / source.name
        for declaration, domain, original, replacement, failure in (
            ("OpenBounded", "NatBound", b"packed @ NatBound(2)", b"packed @ NatBound(1)", ": grade: "),
            ("BuildAndOpen", "NatExact", b"match (Indexed(n + n, payload))", b"match (Indexed(n + 1, payload))", ": grade: "),
            ("BuildAndOpen", "NatExact", b"(Indexed(length, values).Length)> same", b"(Indexed(length + 1, values).Length)> same", ": grade: "),
            ("OpenIndexed", "NatExact", b"Vec<Nat, (Length)> Payload", b"Vec<Nat, (Payload + 1)> Payload", ": unsupported: "),
        ):
            ensure(raw.count(original) == 1, f"pair control does not identify one occurrence: {original!r}")
            changed.write_bytes(raw.replace(original, replacement))
            status, output, error = _source_command(changed, declaration, "--domain", domain)
            ensure(status == 1 and not output and failure in error, error)

        asymmetric = raw.replace(b"packed @ NatExact(2)", b"packed @ NatExact(3)").replace(
            b"=> (1, ((Indexed(length, payload)", b"=> (length, ((Indexed(length, payload)")
        ensure(asymmetric != raw, "missing asymmetric pair control")
        changed.write_bytes(asymmetric)
        status, output, error = _source_command(changed, "OpenIndexed")
        ensure(status == 1 and not output and ": grade: " in error, error)
        verify_source_certificate(directory, result["kernel_sha256"], result["gallina"],
                                  "source_check_core_sound")

    status, output, error = _source_command(source, "OpenStereo")
    ensure(status == 0, error)
    stereo = json.loads(output)
    n, samples = stereo["binders"]
    ensure(stereo["dependencies"] == ["StereoFrame"] and n["computation"] == samples["computation"] == 0
           and n["type"] == 4 and samples["type"] == 2,
           "indexed family replay lost the record identity or confused type and computation demand")
    length_row = {"name": "n", "uses": 2, "span": n["span"]}
    ensure(samples["annotation_type_uses"] == [length_row]
           and stereo["result_type_uses"] == [length_row],
           "indexed family replay lost a dependency in the telescope or specialized motive")

    with tempfile.TemporaryDirectory(prefix="holdfast-indexed-family-controls-") as temporary:
        directory = Path(temporary)
        changed = directory / source.name
        changed.write_bytes(raw.replace(b"NatExact(0)", b"NatBound(1)").replace(b"NatExact", b"NatBound"))
        status, output, error = _source_command(changed, "OpenStereo", "--domain", "NatBound")
        ensure(status == 0, error)
        bounded_n, bounded_samples = json.loads(output)["binders"]
        ensure(bounded_n["computation"] == bounded_samples["computation"] == 0
               and bounded_n["type"] == n["type"] and bounded_samples["type"] == samples["type"],
               "bounded indexed family replay changed exact type demand")

        for original, replacement in (
            (b"Vec<Nat, (n + n + 1)> samples", b"Vec<Nat, (n + n + 2)> samples"),
            (b"match (StereoFrame(n, samples))", b"match (StereoMirror(n, samples))"),
            (b"Vec<Nat, (frame.Ticks)>", b"Vec<Nat, (frame.Samples)>"),
        ):
            ensure(original in raw, f"indexed family control is absent: {original!r}")
            changed.write_bytes(raw.replace(original, replacement))
            status, output, error = _source_command(changed, "OpenStereo")
            ensure(status == 1 and not output and ": grade: " in error, error)
        verify_source_certificate(directory, stereo["kernel_sha256"], stereo["gallina"],
                                  "source_check_core_sound")


def _elaborate_command(path: Path) -> tuple[int, str, str]:
    output, error = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(output), contextlib.redirect_stderr(error):
        status = parser_main(["elaborate", str(path)])
    return status, output.getvalue(), error.getvalue()


def _general_modal_source_replay() -> None:
    source = TOOLS / "tests" / "fixtures" / "graded-modal-general.hf"
    raw = source.read_text(encoding="utf-8")
    reports: dict[str, Any] = {}
    for declaration, expected in (
        ("OpenNested", [("n", 2, 0)]),
        ("DuplicateBoxed", [("packed", 1, 0)]),
        ("WrapVec", [("n", 0, 2), ("values", 2, 0)]),
        ("UnpackVec", [("n", 0, 3), ("packed", 1, 0)]),
        ("UseWrapVec", [("m", 0, 4), ("items", 2, 0)]),
        ("ModalLet", [("n", 0, 4), ("values", 1, 0)]),
    ):
        status, output, error = _source_command(source, declaration)
        ensure(status == 0, error)
        report = json.loads(output)
        demands = [(b["name"], b["computation"], b["type"]) for b in report["binders"]]
        ensure(demands == expected, f"wrong generalized modal demands for {declaration}: {demands}")
        reports[declaration] = report
    use_wrap = reports["UseWrapVec"]

    with tempfile.TemporaryDirectory(prefix="holdfast-general-modal-") as temporary:
        directory = Path(temporary)
        changed = directory / source.name
        proof = directory / "Generated.v"

        status, gallina, error = _elaborate_command(source)
        ensure(status == 0 and all(f"Graded replay {name} NatExact: SHA256" in gallina
                                   for name in ("OpenNested", "DuplicateBoxed", "WrapVec",
                                                "UnpackVec", "UseWrapVec", "ModalLet")), error)
        unit_text, _ = rocq_cache.use_cached_prelude(gallina + """
Import HoldFast_GradedModalGeneral.
Theorem open_nested_doubles : forall n, holdfast_d3_OpenNested n = n + n.
Proof. reflexivity. Qed.
Print Assumptions open_nested_doubles.
""", directory)
        proof.write_text(unit_text, encoding="utf-8")
        kernel = subprocess.run([*proofenv.rocq_command(), "-q", proof.name], cwd=directory,
                                capture_output=True, text=True, encoding="utf-8", check=False, timeout=30)
        ensure(kernel.returncode == 0, kernel.stderr)
        solver_ledger.audit(kernel.stdout, 1, "GradedModalGeneral", ())

        for original, replacement, failure in (
            ("Box<Box<Nat, 1>, 2> packed", "Box<Box<Nat, 1>, 1> packed", "fails exact computation demand"),
            ("Vec<Nat, n> values @ NatExact(2, 0)", "Vec<Nat, n> values @ NatExact(1, 0)",
             "fails exact computation demand"),
            ("WrapVec(m + m, items)", "WrapVec(m, items)", "fails exact computation demand"),
            ("Nat n @ NatExact(0, 3)", "Nat n @ NatExact(0, 2)", "fails exact type-use demand"),
            ("Nat n @ NatExact(0, 4)", "Nat n @ NatExact(1, 4)", "fails exact computation demand"),
        ):
            ensure(original in raw, f"missing generalized modal control: {original!r}")
            changed.write_text(raw.replace(original, replacement), encoding="utf-8")
            status, output, error = _elaborate_command(changed)
            ensure(status == 1 and not output and failure in error, error)

        verify_source_certificate(directory, use_wrap["kernel_sha256"], use_wrap["gallina"],
                                  "source_check_core_sound")


def _sums_and_presence_modal_replay() -> None:
    sums = TOOLS / "tests" / "fixtures" / "graded-sums.hf"
    sums_raw = sums.read_text(encoding="utf-8")
    presence = TOOLS / "tests" / "fixtures" / "graded-presence.hf"
    presence_raw = presence.read_text(encoding="utf-8")

    with tempfile.TemporaryDirectory(prefix="holdfast-sums-presence-") as temporary:
        directory = Path(temporary)
        candidate = directory / "Candidate.hf"
        proof = directory / "Generated.v"

        status, gallina, error = _elaborate_command(sums)
        ensure(status == 0 and all(f"Graded replay {name} NatExact: SHA256" in gallina
                                   for name in ("ExactIf", "ExactChoice", "MakeLeft", "ExactEither")), error)
        unit_text, _ = rocq_cache.use_cached_prelude(gallina + """
Import HoldFast_GradedSums.
Theorem exact_choice_runs : forall n, holdfast_d7_ExactChoice (holdfast_d1_Choice_First n) = n.
Proof. reflexivity. Qed.
Print Assumptions exact_choice_runs.
""", directory)
        proof.write_text(unit_text, encoding="utf-8")
        kernel = subprocess.run([*proofenv.rocq_command(), "-q", proof.name], cwd=directory,
                                capture_output=True, text=True, encoding="utf-8", check=False, timeout=30)
        ensure(kernel.returncode == 0, kernel.stderr)
        solver_ledger.audit(kernel.stdout, 1, "GradedSums", ())

        status, output, error = _source_command(sums, "ExactEither")
        ensure(status == 0, error)
        exact_either = json.loads(output)
        verify_source_certificate(directory, exact_either["kernel_sha256"], exact_either["gallina"],
                                  "source_check_core_sound")

        for original, replacement in (
            ("if (cond) x + 1 else 2 + x", "if (cond) x + x else x"),
            ("First(n) => n", "First(n) => 1"),
        ):
            ensure(original in sums_raw, f"missing sums exact control: {original!r}")
            candidate.write_text(sums_raw.replace(original, replacement), encoding="utf-8")
            status, output, error = _elaborate_command(candidate)
            ensure(status == 1 and not output and "fails exact computation demand" in error, error)

        bounded_if = """module BoundedIf;
union Either<A, B> {
    Left(A value);
    Right(B value);
}
definition Nat JoinIf(bool b @ NatBound(1), Nat x @ NatBound(2), Nat y @ NatBound(1)) =>
    if (b) x + x else y;
definition Nat DropSum(Either<Nat, bool> e @ NatBound(1)) =>
    match (e) as whole : Nat {
        Left(x) => 1,
        Right(flag) => 2,
    };
"""
        candidate.write_text(bounded_if, encoding="utf-8")
        status, output, error = _source_command(candidate, "JoinIf", "--domain", "NatBound")
        ensure(status == 0, error)
        status, output, error = _source_command(candidate, "DropSum", "--domain", "NatBound")
        ensure(status == 0, error)
        candidate.write_text(bounded_if.replace("x @ NatBound(2)", "x @ NatBound(1)"), encoding="utf-8")
        status, output, error = _source_command(candidate, "JoinIf", "--domain", "NatBound")
        ensure(status == 1 and not output and "fails bounded computation demand" in error, error)

        status, gallina, error = _elaborate_command(presence)
        ensure(status == 0 and all(f"Graded replay {name} Presence: SHA256" in gallina
                                   for name in ("BranchPresence", "SumPresence", "TypePresence")), error)
        status, output, error = _source_command(presence, "TypePresence", "--domain", "Presence")
        ensure(status == 0, error)
        presence_report = json.loads(output)
        verify_source_certificate(directory, presence_report["kernel_sha256"], presence_report["gallina"],
                                  "source_check_core_sub_sound")

        for original, replacement, failure in (
            ("if (b) x + x else 0", "if (b) x + x else y", "fails presence computation demand"),
            ("Nat n @ Presence(0, 1)", "Nat n @ Presence(0, 0)", "fails presence type-use demand"),
        ):
            ensure(original in presence_raw, f"missing presence control: {original!r}")
            candidate.write_text(presence_raw.replace(original, replacement), encoding="utf-8")
            status, output, error = _elaborate_command(candidate)
            ensure(status == 1 and not output and failure in error, error)


def _symbolic_sum_demand() -> None:
    source = """module SymbolicSum;

union Choice { Left(Nat value); Right(Nat value); }

public definition Nat Choose<grade q : DemandDomain>(
    Choice item @ DemandDomain(q),
    Fn(Nat value @ q) -> Nat apply @ DemandDomain(1)
) =>
    match (item) {
        Left(x) => apply(x),
        Right(y) => apply(y),
    };
"""
    with tempfile.TemporaryDirectory(prefix="holdfast-symbolic-sum-") as temporary:
        directory = Path(temporary)
        candidate = directory / "SymbolicSum.hf"
        for domain, theorem in (("NatExact", "source_check_core_sound"),
                                ("NatBound", "source_check_core_sub_sound")):
            candidate.write_text(source.replace("DemandDomain", domain), encoding="utf-8")
            for status, output, error in (_source_command(candidate, "Choose", "--domain", domain),
                                          _elaborate_command(candidate)):
                ensure(status == 1 and not output and
                       ":9:5: grade: sum match demand must be nonzero for every grade assignment" in error, error)

            positive = source.replace("DemandDomain(q)", "DemandDomain(q + 1)").replace("@ q)", "@ (q + 1))")
            positive = positive.replace("DemandDomain", domain)
            candidate.write_text(positive, encoding="utf-8")
            status, output, error = _source_command(candidate, "Choose", "--domain", domain)
            ensure(status == 0, error)
            report = json.loads(output)
            ensure("Theorem source_sum_demands_positive" in report["gallina"],
                   "graded certificate lost the universal sum demand premise")
            verify_source_certificate(directory, report["kernel_sha256"], report["gallina"], theorem)
            status, output, error = _elaborate_command(candidate)
            ensure(status == 0 and bool(output), error)

        joined = source.replace("DemandDomain(q)", "NatBound(q + 1)").replace("DemandDomain", "NatBound")
        joined = joined.replace("Right(y) => apply(y)", "Right(y) => y")
        candidate.write_text(joined, encoding="utf-8")
        status, output, error = _source_command(candidate, "Choose", "--domain", "NatBound")
        ensure(status == 0 and "Definition source_sum_demands : list BoundExpr := [(BoundMax" in
               json.loads(output)["gallina"], error)

        for domain, nonzero_expr, theorem, checker_fn, can_elaborate in (
            ("Presence", "q + 1", "source_check_core_sub_sound", "gexpr_nonzero_presenceb", True),
            ("Linear", "LOne + q", "source_check_core_sound", "gexpr_nonzero_linearb", False),
            ("Affine", "q + 1", "source_check_core_sub_sound", "gexpr_nonzero_affineb", False),
            ("SecurityLoHi", "Hi + q", "source_check_core_sub_sound", "gexpr_nonzero_securityb", False),
        ):
            candidate.write_text(source.replace("DemandDomain", domain), encoding="utf-8")
            checks = [_source_command(candidate, "Choose", "--domain", domain)]
            if can_elaborate:
                checks.append(_elaborate_command(candidate))
            for status, output, error in checks:
                ensure(status == 1 and not output and
                       ":9:5: grade: sum match demand must be nonzero for every grade assignment" in error, error)

            positive = source.replace("DemandDomain(q)", f"DemandDomain({nonzero_expr})").replace(
                "@ q)", f"@ ({nonzero_expr}))",
            )
            positive = positive.replace("DemandDomain", domain)
            candidate.write_text(positive, encoding="utf-8")
            status, output, error = _source_command(candidate, "Choose", "--domain", domain)
            ensure(status == 0, f"{domain}: {error}")
            report = json.loads(output)
            ensure("Theorem source_sum_demands_positive" in report["gallina"]
                   and checker_fn in report["gallina"],
                   f"graded certificate lost finite-domain nonzero theorem for {domain}")
            verify_source_certificate(directory, report["kernel_sha256"], report["gallina"], theorem)
            if can_elaborate:
                status, output, error = _elaborate_command(candidate)
                ensure(status == 0 and bool(output), f"{domain} elaborate: {error}")

        lit_presence = source.replace("DemandDomain(q)", "Presence(true)").replace("@ q)", "@ Presence(true))")
        lit_presence = lit_presence.replace("DemandDomain", "Presence")
        candidate.write_text(lit_presence, encoding="utf-8")
        status, output, error = _source_command(candidate, "Choose", "--domain", "Presence")
        ensure(status == 0, error)

        compile_unit = [*proofenv.rocq_command(), "-q"]
        rocq_cache.materialize_repo_units(TOOLS.parent, directory, ("graded_pure.v", "graded_domains.v"),
                                          compiler=compile_unit)
        audit = directory / "NonzeroAudit.v"
        nonzero_thms = (
            "gexpr_nonzero_presence_sound",
            "gexpr_nonzero_linear_sound",
            "gexpr_nonzero_affine_sound",
            "gexpr_nonzero_security_sound",
        )
        audit.write_text(
            "Require Import graded_domains.\n"
            + "".join(f"Print Assumptions GradedDomains.{name}.\n" for name in nonzero_thms),
            encoding="utf-8",
        )
        audited = subprocess.run([*compile_unit, audit.name], cwd=directory, capture_output=True,
                                 text=True, encoding="utf-8", check=True, timeout=60)
        solver_ledger.audit(audited.stdout, len(nonzero_thms), "GradedDomainsNonzero", ())


def _symbolic_type_correspondence() -> None:
    box_mismatch = """module SymbolicBoxTypes;
record Box<T, grade q : DemandDomain>(T Value @ q);
public definition Box<Nat, r> ReturnMismatch<grade q : DemandDomain, grade r : DemandDomain>(
    Box<Nat, q> packed @ DemandDomain(1)
) => packed;
public definition Nat AppMismatch<grade q : DemandDomain, grade r : DemandDomain>(
    Fn(Box<Nat, r> expected @ DemandDomain(1)) -> Nat useBox @ DemandDomain(1),
    Box<Nat, q> packed @ DemandDomain(1)
) => useBox(packed);
"""
    bound_poly = """module SymbolicBoundBoxTypes;
record Box<T, grade q : NatBound>(T Value @ q);
public definition Box<Nat, q> WeakenBox<grade q : NatBound>(
    Box<Nat, (q + 1)> packed @ NatBound(1)
) => packed;
public definition Fn(Box<Nat, (q + 1)> b @ NatBound(1)) -> Nat WeakenCallback<grade q : NatBound>(
    Fn(Box<Nat, q> b @ NatBound(1)) -> Nat cb @ NatBound(1)
) => cb;
public definition Fn(Vec<Nat, (packed.Value)> values @ NatBound(1)) -> Vec<Nat, (packed.Value)>
DependentOpen<grade q : NatBound>(Box<Nat, q> packed @ NatBound(1)) =>
    match (packed) as whole : Fn(Vec<Nat, (whole.Value)> values @ NatBound(1)) -> Vec<Nat, (whole.Value)> {
        Box(n) => (Vec<Nat, (Box<Nat, q>(n).Value)> values @ NatBound(1)) => values,
    };
"""
    exact_comm = """module SymbolicExactBoxTypes;
record Box<T, grade q : NatExact>(T Value @ q);
public definition Box<Nat, (r + q)> CommuteBox<grade q : NatExact, grade r : NatExact>(
    Box<Nat, (q + r)> packed @ NatExact(1)
) => packed;
"""
    with tempfile.TemporaryDirectory(prefix="holdfast-symbolic-types-") as temporary:
        directory = Path(temporary)
        candidate = directory / "SymbolicTypes.hf"
        for domain, label, can_elaborate in (
            ("NatExact", "exact", True),
            ("NatBound", "bounded", True),
            ("Presence", "presence", True),
            ("Linear", "linear", False),
            ("Affine", "affine", False),
            ("SecurityLoHi", "security", False),
        ):
            candidate.write_text(box_mismatch.replace("DemandDomain", domain), encoding="utf-8")
            for decl in ("ReturnMismatch", "AppMismatch"):
                status, output, error = _source_command(candidate, decl, "--domain", domain)
                ensure(status == 1 and not output and f"fails symbolic {label} type demand verification" in error,
                       f"{domain}/{decl}: {error}")
            if can_elaborate:
                status, output, error = _elaborate_command(candidate)
                ensure(status == 1 and not output and bool(error), f"{domain} elaborate: {error}")

        candidate.write_text(bound_poly, encoding="utf-8")
        for decl in ("WeakenBox", "WeakenCallback", "DependentOpen"):
            status, output, error = _source_command(candidate, decl, "--domain", "NatBound")
            ensure(status == 0, f"{decl}: {error}")
            report = json.loads(output)
            verify_source_certificate(directory, report["kernel_sha256"], report["gallina"],
                                      "source_check_core_sub_sound")

        # DependentOpen also elaborates end-to-end when indices match definitionally.
        dependent_only = "\n".join(bound_poly.splitlines()[:2] + bound_poly.splitlines()[8:]) + "\n"
        candidate.write_text(dependent_only, encoding="utf-8")
        status, output, error = _elaborate_command(candidate)
        ensure(status == 0 and bool(output), error)

        # Strengthening Box<Nat, q> to Box<Nat, q + 1> must be refused.
        strengthen = bound_poly.replace(
            "Box<Nat, q> WeakenBox<grade q : NatBound>(\n    Box<Nat, (q + 1)> packed",
            "Box<Nat, (q + 1)> WeakenBox<grade q : NatBound>(\n    Box<Nat, q> packed",
        )
        ensure(strengthen != bound_poly, "missing strengthening control")
        candidate.write_text(strengthen, encoding="utf-8")
        status, output, error = _source_command(candidate, "WeakenBox", "--domain", "NatBound")
        ensure(status == 1 and not output and ": grade: " in error, error)

        candidate.write_text(exact_comm, encoding="utf-8")
        status, output, error = _source_command(candidate, "CommuteBox", "--domain", "NatExact")
        ensure(status == 0, error)
        comm_report = json.loads(output)
        verify_source_certificate(directory, comm_report["kernel_sha256"], comm_report["gallina"],
                                  "source_check_core_sound")


def cases() -> list[Case]:
    return [Case("natural box promotion and dependent elimination replay", _replay, lane="toolchain"),
            Case("graded box declaration, motive and telescope source replay", _source_replay, lane="toolchain"),
            Case("bounded box declaration and dependent motive source replay", _bounded_source_replay, lane="toolchain"),
            Case("graded dependent pair tensor and motive source replay", _dependent_pair_source_replay, lane="toolchain"),
            Case("generalized modal boxes, dependent calls and modal let replay", _general_modal_source_replay,
                 lane="toolchain"),
            Case("graded booleans, finite sums and Presence domain modal replay", _sums_and_presence_modal_replay,
                 lane="toolchain"),
            Case("symbolic sum matches require a positive demand under every grade assignment", _symbolic_sum_demand,
                 lane="toolchain"),
            Case("symbolic type correspondence enforces Box conversion and subgrading in Rocq",
                 _symbolic_type_correspondence, lane="toolchain")]
