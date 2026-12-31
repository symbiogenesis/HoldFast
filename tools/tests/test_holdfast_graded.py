# SPDX-License-Identifier: Apache-2.0
"""Replay the pure graded kernel trial and audit its principal proofs."""

import contextlib
import hashlib
import io
import json
import subprocess
import tempfile
import threading
import time
from collections.abc import Iterable
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from unittest.mock import Mock, patch

from tests.graded_certificate import verify_source_certificate
from tests.harness import TOOLS, Case, ensure, raises
from toolchain import (
    HoldFastError,
    diagnostic_session,
    elaborate_types,
    graded_replay,
    graded_source,
    proofenv,
    rocq_cache,
    solver_ledger,
)
from toolchain import elaborate as hf_elaborate
from toolchain import parser as hf_parser
from toolchain.cli.holdfast_parser import main as parser_main
from toolchain.elaborate_protocol import _SurfaceSyntaxDecoder
from toolchain.graded_domains import GAdd, GLit, GMul, GradeDomain, GVar

INDEPENDENT_CASES = True
_MULTI_BINDER = TOOLS / "tests" / "fixtures" / "graded-multi-binder.hf"

_PURE_PROOFS = (
    "check_sound",
    "substitute_telescope_sound",
    "substitute_type_telescope_sound",
    "separate_computation_and_type_use",
    "specialize_dependent_function",
    "scale_computation_through_application",
    "reject_wrong_exact_allowance",
    "reject_unbound_type_index",
    "reject_capture_of_nested_type_binder",
    "rewrite_later_telescope_rows",
    "reject_stale_type_use_certificate",
    "reject_stale_substitution_row",
    "type_valued_identity_demands",
    "specialize_type_identity",
    "reject_type_in_its_own_universe",
    "reject_type_identity_computation_allowance",
    "rewrite_later_type_telescope_rows",
    "reject_stale_type_telescope_row",
)
_DOMAIN_PROOFS = (
    "NatExact",
    "NatBound",
    "Presence",
    "exact_to_bound",
    "bound_to_presence",
    "substitution_commutes_with_translation",
    "exact_substitution_agrees_with_pure",
    "check_rows_spec",
    "exact_reconstructs_containing_telescope",
    "exact_rejects_relaxation",
    "bound_accepts_relaxation",
    "exact_rejects_stale_dependency",
    "bound_rejects_stale_dependency",
    "presence_reconstructs_dependency",
    "presence_cannot_recover_counts",
)
_DOMAIN_EXPR_PROOFS = (
    "normalize_gexpr_sound",
    "gexpr_allows_sound",
    "gexpr_eqb_sound",
    "bound_expr_positive_sound",
    "bound_expr_allows_sound",
    "gexpr_nonzero_presence_sound",
    "gexpr_nonzero_linear_sound",
    "gexpr_nonzero_affine_sound",
    "gexpr_nonzero_security_sound",
)


def _closed_assumption_script(theorems: Iterable[str], *, report: str | None = None) -> str:
    """Audit the union of transitive assumptions of every named proof."""
    members = ", ".join(f"@{theorem}" for theorem in theorems)
    redirect = "" if report is None else f'Redirect "{report}" '
    return (
        f"Definition holdfast_proofs_under_audit := ({members}, tt).\n"
        f"{redirect}Print Assumptions holdfast_proofs_under_audit.\n"
    )


def _compile_rocq(
    directory: Path,
    name: str,
    *,
    compiler: list[str] | None = None,
    timeout: int = 60,
) -> subprocess.CompletedProcess[str]:
    result = rocq_cache.compile_cached_unit(
        directory,
        name,
        compiler=[*proofenv.rocq_command(), "-q"] if compiler is None else compiler,
        timeout=timeout,
    )
    ensure(result.returncode == 0, result.stderr)
    return result


def _replay(unit: str, module: str, proofs: tuple[str, ...], dependencies: tuple[str, ...] = (),
            generated: tuple[tuple[str, str], ...] = (), *,
            batch: rocq_cache.BatchChecker | None = None) -> None:
    compile_unit = [*proofenv.rocq_command(), "-q"]
    with contextlib.ExitStack() as stack:
        if batch is None:
            directory = Path(stack.enter_context(tempfile.TemporaryDirectory(prefix="holdfast-graded-")))
        else:
            directory = batch.work_dir
        units = [
            *((f"{name}.v", gallina.encode("utf-8")) for name, gallina in generated),
            *((f"{name}.v", (TOOLS / "rocq" / f"{name}.v").read_bytes()) for name in (*dependencies, unit)),
        ]
        rocq_cache.materialize_units(directory, units, compiler=compile_unit)
        audit_stem = batch.unique_stem(f"GradeAudit_{unit}") if batch is not None else "GradeAudit"
        audit = directory / f"{audit_stem}.v"
        audit.write_text(
            f"Require Import {unit}.\n" + _closed_assumption_script(f"{module}.{name}" for name in proofs),
            encoding="utf-8",
        )
        report = _compile_rocq(directory, audit.name, compiler=compile_unit, timeout=180)
        solver_ledger.audit(report.stdout, 1, module, ())
        if batch is not None:
            batch.register(unit)
        else:
            rocq_cache.check_kernel(directory, [unit])


def _source_command(path: Path, declaration: str, *options: str) -> tuple[int, str, str]:
    output, error = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(output), contextlib.redirect_stderr(error):
        status = parser_main(["check-grades", str(path), declaration, *options])
    return status, output.getvalue(), error.getvalue()


def _elaborate_command(path: Path, *options: str) -> tuple[int, str, str]:
    output, error = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(output), contextlib.redirect_stderr(error):
        status = parser_main(["elaborate", str(path), *options])
    return status, output.getvalue(), error.getvalue()


def _default_source_replay() -> None:
    fixtures = TOOLS / "tests" / "fixtures"
    definitions = {
        "graded-dependent.hf": ("Specialize NatExact", "Quadruple NatExact"),
        "graded-bounded.hf": ("Specialize NatBound",),
        "graded-dependent-pair.hf": ("OpenStereo NatExact", "OpenBounded NatBound"),
    }
    closed_box = """module ClosedBox;
record Box<T, grade q : NatExact>(T Value @ q);
definition Nat ReadTwice(Nat n @ NatExact(4)) =>
    match (Box<Nat, 2>(n + n)) as whole : Nat {
        Box(x) => x + x,
    };
"""
    with tempfile.TemporaryDirectory(prefix="holdfast-default-grades-") as temporary:
        directory = Path(temporary)
        source = directory / "Candidate.hf"
        proof = directory / "Generated.v"
        cases = [(fixtures / name, labels) for name, labels in definitions.items()]
        for domain, allowance in (("NatExact", "4"), ("NatBound", "5")):
            candidate = directory / f"Closed{domain}.hf"
            candidate.write_text(closed_box.replace("NatExact(4)", f"{domain}({allowance})")
                                 .replace("NatExact", domain), encoding="utf-8")
            cases.append((candidate, (f"ReadTwice {domain}",)))
        for candidate, labels in cases:
            status, output, error = _elaborate_command(candidate)
            ensure(status == 0 and all(f"Graded replay {label}: SHA256" in output for label in labels), error)
            unit_text, _ = rocq_cache.use_cached_prelude(output, directory)
            proof.write_text(unit_text, encoding="utf-8")
            _compile_rocq(directory, proof.name, timeout=30)
        callback_header = "module Callback;\ndefinition Nat Call(Fn(Nat n @ NatExact(1)) -> Nat f @ NatExact(1)) => f(0);\n"
        callback_positive = directory / "CallbackPositive.hf"
        callback_positive.write_text(callback_header, encoding="utf-8")
        status, output, error = _elaborate_command(callback_positive)
        ensure(status == 0 and "Graded replay Call NatExact: SHA256" in output, error)
        unit_text, _ = rocq_cache.use_cached_prelude(output, directory)
        proof.write_text(unit_text, encoding="utf-8")
        _compile_rocq(directory, proof.name, timeout=30)
        box_interface = (
            closed_box
            + "definition Box<Nat, 2> Escape(Nat n @ NatExact(2)) => Box<Nat, 2>(n);\n"
            + "definition Nat UseEscape(Nat n @ NatExact(2)) => match (Escape(n)) as whole : Nat { Box(x) => x + x, };\n"
        )
        box_positive = directory / "BoxInterfacePositive.hf"
        box_positive.write_text(box_interface, encoding="utf-8")
        status, output, error = _elaborate_command(box_positive)
        ensure(status == 0 and all(f"Graded replay {name} NatExact: SHA256" in output
                                   for name in ("ReadTwice", "Escape", "UseEscape")), error)
        unit_text, _ = rocq_cache.use_cached_prelude(output, directory)
        proof.write_text(unit_text, encoding="utf-8")
        _compile_rocq(directory, proof.name, timeout=30)
        for candidate, message in (
            ((fixtures / "graded-dependent.hf").read_text(encoding="utf-8")
             .replace("NatExact(4)", "NatExact(3)"), "fails exact computation demand"),
            (closed_box.replace("NatExact(4)", "NatBound(3)").replace("NatExact", "NatBound"),
             "fails bounded computation demand"),
            (closed_box + "definition Nat Unchecked(Nat n) => Box<Nat, 2>(n).Value;\n",
             "graded Box operations require an annotated pure definition"),
            (box_interface + "definition Nat Unchecked(Nat n) => Escape(n).Value;\n",
             "uses a graded Box interface and requires a checked caller"),
            (box_interface.replace("UseEscape(Nat n @ NatExact(2))", "UseEscape(Nat n @ NatExact(1))"),
             "fails exact computation demand"),
            (callback_header + "definition Nat Unchecked() => Call((Nat n) => n);\n",
             "accepts a graded callback and requires a checked caller"),
            (callback_header + "definition Nat BadGrade(Nat x @ NatExact(0)) => Call((Nat n @ NatExact(2)) => n + n);\n",
             "fails exact computation demand"),
        ):
            source.write_text(candidate, encoding="utf-8")
            status, output, error = _elaborate_command(source)
            ensure(status == 1 and not output and message in error, error)


def _demand(bindings: list[dict[str, object]]) -> list[tuple[object, object, object]]:
    return [(binding["name"], binding["computation"], binding["type"]) for binding in bindings]


def _value_application() -> None:
    source = TOOLS / "tests" / "fixtures" / "graded-application.hf"
    raw = source.read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory(prefix="holdfast-graded-application-") as temporary:
        directory = Path(temporary)
        candidate = directory / source.name
        proof = directory / "Generated.v"
        for domain, spelling in (("NatExact", "Preserve"), ("NatBound", "(Preserve)")):
            text = raw.replace("NatExact", domain).replace("Preserve(n + n, values)", f"{spelling}(n + n, values)")
            candidate.write_text(text, encoding="utf-8")
            status, output, error = _elaborate_command(candidate)
            ensure(status == 0 and all(f"Graded replay {name} {domain}: SHA256" in output
                                       for name in ("Preserve", "Route", "Run")), error)
            unit_text, _ = rocq_cache.use_cached_prelude(output + """
Import HoldFast_GradedApplication.
Example route_preserves_samples : forall n (values : holdfast_Vec nat (n + n)),
  holdfast_d1_Route n values = values.
Proof. reflexivity. Qed.
Example run_doubles_seed : forall n, holdfast_d2_Run n = n + n.
Proof. reflexivity. Qed.
""", directory)
            proof.write_text(unit_text, encoding="utf-8")
            _compile_rocq(directory, proof.name, timeout=30)

            status, output, error = _source_command(candidate, "Route", "--domain", domain)
            ensure(status == 0, error)
            result = json.loads(output)
            n, values = result["binders"]
            ensure(_demand([n, values]) == [("n", 0, 4), ("values", 1, 0)], "wrong dependent call demands")
            row = [{"name": "n", "uses": 2, "span": n["span"]}]
            ensure(values["annotation_type_uses"] == result["result_type_uses"] == row,
                   "application did not preserve the vector dependency")
            ensure(result["dependencies"] == ["Preserve"], "named call lost its checked dependency")

            status, output, error = _source_command(candidate, "Run", "--domain", domain)
            ensure(status == 0 and _demand(json.loads(output)["binders"]) == [("seed", 2, 0)], error)

        for before, after in (
            ("Preserve(n + n, values)", "Preserve(n, values)"),
            ("(Nat argument @ NatExact(2)) => argument + argument", "(Nat argument @ NatExact(1)) => argument"),
        ):
            candidate.write_text(raw.replace(before, after), encoding="utf-8")
            status, output, error = _elaborate_command(candidate)
            ensure(status == 1 and not output and "fails exact computation demand" in error, error)


def _graded_let() -> None:
    source = TOOLS / "tests" / "fixtures" / "graded-let.hf"
    raw = source.read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory(prefix="holdfast-graded-let-") as temporary:
        directory = Path(temporary)
        candidate = directory / source.name
        proof = directory / "Generated.v"
        for domain, repeat_n, local_allowance in (("NatExact", 4, 2), ("NatBound", 6, 3)):
            text = (
                raw.replace("Repeat(Nat n @ NatExact(4))", f"Repeat(Nat n @ {domain}({repeat_n}))")
                .replace("local @ NatExact(2)", f"local @ {domain}({local_allowance})")
                .replace("NatExact", domain)
            )
            candidate.write_text(text, encoding="utf-8")
            status, output, error = _elaborate_command(candidate)
            ensure(status == 0 and all(f"Graded replay {name} {domain}: SHA256" in output
                                       for name in ("Repeat", "Unused", "Shape")), error)
            unit_text, _ = rocq_cache.use_cached_prelude(output + """
Import HoldFast_GradedLet.
Example repeat_value : forall n, holdfast_d0_Repeat n = (n + n) + (n + n).
Proof. reflexivity. Qed.
Example unused_value : forall n, holdfast_d1_Unused n = 7.
Proof. reflexivity. Qed.
Example keep_shape : forall n (values : holdfast_Vec nat (n + n)),
  holdfast_d2_Shape n values = values.
Proof. reflexivity. Qed.
""", directory)
            proof.write_text(unit_text, encoding="utf-8")
            _compile_rocq(directory, proof.name, timeout=30)

            for name, expected_n in (("Repeat", ("n", repeat_n, 0)), ("Unused", ("n", 0, 0))):
                status, output, error = _source_command(candidate, name, "--domain", domain)
                ensure(status == 0, error)
                result = json.loads(output)
                ensure(_demand(result["binders"]) == [expected_n] and "CLet" in result["gallina"],
                       f"{name} lost the initializer's demand")
            status, output, error = _source_command(candidate, "Shape", "--domain", domain)
            ensure(status == 0, error)
            result = json.loads(output)
            n, values = result["binders"]
            ensure(_demand([n, values]) == [("n", 0, 4), ("values", 1, 0)], "wrong specialized let demands")
            row = [{"name": "n", "uses": 2, "span": n["span"]}]
            ensure(values["annotation_type_uses"] == result["result_type_uses"] == row,
                   "let substitution did not preserve the dependent rows")

            negative_cases = [
                (text.replace(f"local @ {domain}({local_allowance})", f"local @ {domain}(1)"), "computation demand"),
                (
                    text.replace("(n + n)>", "n>"),
                    "type-use demand" if domain == "NatExact" else "differs from the declared dependent type",
                ),
            ]
            if domain == "NatExact":
                negative_cases.append(
                    (text.replace("Unused(Nat n @ NatExact(0))", "Unused(Nat n @ NatExact(2))"), "computation demand")
                )
            for change, failure in negative_cases:
                candidate.write_text(change, encoding="utf-8")
                status, output, error = _elaborate_command(candidate)
                ensure(status == 1 and not output and failure in error, error)


def _graded_let_modal() -> None:
    source = TOOLS / "tests" / "fixtures" / "graded-let-modal.hf"
    raw = source.read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory(prefix="holdfast-graded-let-modal-") as temporary:
        directory = Path(temporary)
        candidate = directory / source.name
        proof = directory / "Generated.v"
        for domain, packed_allowance in (("NatExact", 1), ("NatBound", 2)):
            text = raw.replace("NatExact(1, 2)", f"{domain}({packed_allowance}, 2)").replace("NatExact", domain)
            candidate.write_text(text, encoding="utf-8")
            status, gallina, error = _elaborate_command(candidate)
            ensure(status == 0 and all(f"Graded replay {name} {domain}: SHA256" in gallina
                                       for name in ("Unpack", "CopyAndOpen", "Relay", "LocalCallback")), error)
            unit_text, _ = rocq_cache.use_cached_prelude(gallina + """
Import HoldFast_GradedLetModal.
Example unpack_doubles : forall n, holdfast_d3_Unpack (holdfast_d1_Box_ctor nat 2 n) = n + n.
Proof. reflexivity. Qed.
Example copied_box_keeps_values : forall n (values : holdfast_Vec nat n),
  holdfast_d4_CopyAndOpen (holdfast_d1_Box_ctor nat 2 n) values = (n + n, values).
Proof. reflexivity. Qed.
Example copied_callback_keeps_index :
  forall (route : forall i, holdfast_Vec nat i -> holdfast_Vec nat i) n (values : holdfast_Vec nat (n + n)),
  holdfast_d5_Relay route n values = route (n + n) values.
Proof. reflexivity. Qed.
Example local_callback_keeps_index : forall n (values : holdfast_Vec nat (n + n)),
  holdfast_d6_LocalCallback n values = values.
Proof. reflexivity. Qed.
""", directory)
            proof.write_text(unit_text, encoding="utf-8")
            _compile_rocq(directory, proof.name, timeout=30)

            for name, expected_demand, index_uses in (
                ("CopyAndOpen", [("packed", 1, 2), ("values", 1, 0)], 1),
                ("Relay", [("route", 1, 0), ("n", 0, 4), ("values", 1, 0)], 2),
                ("LocalCallback", [("n", 0, 4), ("values", 1, 0)], 2),
            ):
                status, output, error = _source_command(candidate, name, "--domain", domain)
                ensure(status == 0, error)
                result = json.loads(output)
                ensure(_demand(result["binders"]) == expected_demand, f"wrong local binding demands for {name}")
                index, values = result["binders"][-2:]
                row = [{"name": index["name"], "uses": index_uses, "span": index["span"]}]
                ensure(values["annotation_type_uses"] == result["result_type_uses"] == row,
                       f"wrong dependent rows after local binding in {name}")

            for before, after, failure in (
                (f"copy @ {domain}(1, 0)", f"copy @ {domain}(0, 0)", "computation demand"),
                (f"n @ {domain}(0, 4)", f"n @ {domain}(0, 3)", "type-use demand"),
                (f"(value @ {domain}(1))", f"(value @ {domain}(0))", "computation demand"),
                (f"Fn(Vec<Nat, (n + n)> input @ {domain}(1))", f"Fn(Vec<Nat, n> input @ {domain}(1))",
                 "declared dependent type"),
            ):
                candidate.write_text(text.replace(before, after), encoding="utf-8")
                status, output, error = _elaborate_command(candidate)
                ensure(status == 1 and not output and failure in error, error)


def _source_replay() -> None:
    source = TOOLS / "tests" / "fixtures" / "graded-dependent.hf"
    raw = source.read_bytes()
    for declaration, expected in (
        ("PreserveLength", [("length", 0, 2), ("values", 1, 0)]),
        ("Quadruple", [("n", 4, 0)]),
    ):
        status, output, error = _source_command(source, declaration)
        ensure(status == 0, error)
        ensure(_demand(json.loads(output)["binders"]) == expected, f"wrong usage in {declaration}")
    status, output, error = _source_command(source, "Specialize")
    ensure(status == 0, error)
    result = json.loads(output)
    ensure(result["domain"] == "NatExact", "default source grade domain changed")
    ensure(result["source_sha256"] == hashlib.sha256(raw).hexdigest(), "source bytes were lost")
    n, values = result["binders"]
    ensure(_demand([n, values]) == [("n", 0, 4), ("values", 1, 0)], "wrong specialized grades")
    ensure(n["allowance"] == 0 and n["computation_source"] == "body"
           and values["allowance"] == 1 and values["computation_source"] == "signature",
           "exact grade origins changed")
    row = [{"name": "n", "uses": 2, "span": n["span"]}]
    ensure(n["annotation_type_uses"] == [] and values["annotation_type_uses"] == row
           and result["result_type_uses"] == row, "specialized domain and codomain dependencies differ")
    ensure(result["dependencies"] == ["PreserveLength"], "source dependency was lost")

    with tempfile.TemporaryDirectory(prefix="holdfast-graded-source-controls-") as temporary:
        directory = Path(temporary)
        changed = directory / source.name
        labeled_source = raw.replace(b"PreserveLength()(n + n)", b"PreserveLength()(length: n + n)")
        changed.write_bytes(labeled_source)
        status, output, error = _source_command(changed, "Specialize")
        ensure(status == 0, error)
        labeled = json.loads(output)
        ensure(labeled["source_sha256"] == hashlib.sha256(labeled_source).hexdigest(), "labeled source bytes were lost")
        ensure(labeled["binders"] == result["binders"] and labeled["result_type_uses"] == result["result_type_uses"],
               "label changed the specialized demand rows")
        for original, replacement, failure in (
            (b"Nat size @ NatExact(0)", b"Nat size @ NatExact(1)", "exact computation demand"),
            (b"PreserveLength()(n + n)", b"PreserveLength()(n)", "declared dependent type"),
            (b"Vec<Nat, (n + n)> values", b"Vec<Nat, n> values", "declared dependent type"),
        ):
            ensure(raw.count(original) == 1, f"source control does not identify one occurrence: {original!r}")
            changed.write_bytes(raw.replace(original, replacement))
            status, output, error = _source_command(changed, "Specialize")
            ensure(status == 1 and not output and ": grade: " in error and failure in error, error)
        for original, replacement in (
            (b"Nat n @ NatExact(0)", b"const Nat n @ NatExact(0)"),
            (b"Vec<Nat, (n + n)> values", b"owned Vec<Nat, (n + n)> values"),
        ):
            changed.write_bytes(raw.replace(original, replacement))
            status, output, error = _source_command(changed, "Specialize")
            ensure(status == 1 and not output and ": unsupported: " in error, error)
        for declaration in (
            b"definition Nat Invalid(Nat _ @ NatExact(1)) => _;",
            b"definition Nat Invalid(Nat x @ NatExact(0)) => ((Nat x @ NatExact(1)) => x)(0);",
        ):
            changed.write_bytes(b"module Invalid;\n" + declaration + b"\n")
            status, output, error = _source_command(changed, "Invalid")
            ensure(status == 1 and not output and "duplicate or invalid graded binder" in error, error)

        verify_source_certificate(directory, result["kernel_sha256"], result["gallina"],
                                  "source_check_core_sound")


def _bounded_source_replay() -> None:
    source = TOOLS / "tests" / "fixtures" / "graded-bounded.hf"
    raw = source.read_bytes()
    domain = ("--domain", "NatBound")
    status, output, error = _source_command(source, "Specialize", *domain)
    ensure(status == 0, error)
    result = json.loads(output)
    ensure(result["domain"] == "NatBound" and result["source_sha256"] == hashlib.sha256(raw).hexdigest(),
           "bounded certificate lost its grade domain or source bytes")
    n, values = result["binders"]
    ensure(_demand([n, values]) == [("n", 0, 4), ("values", 2, 0)], "wrong bounded signature")
    ensure(n["allowance"] == 0 and n["computation_source"] == "body"
           and values["allowance"] == 2 and values["computation_source"] == "signature",
           "a returned parameter's published bound was reported as body demand")
    row = [{"name": "n", "uses": 2, "span": n["span"]}]
    ensure(values["annotation_type_uses"] == row and result["result_type_uses"] == row,
           "bounded checking changed exact type dependencies")
    ensure(result["dependencies"] == ["PreserveLength"], "bounded source dependency was lost")

    status, output, error = _source_command(source, "PreserveLength", *domain)
    ensure(status == 0, error)
    _, body_values = json.loads(output)["binders"]
    ensure(body_values["name"] == "values" and body_values["computation_source"] == "body"
           and body_values["computation"] == 1 and body_values["allowance"] == 2,
           f"body demand and allowance must remain distinct: {body_values}")

    status, output, error = _source_command(source, "ScalePublishedBound", *domain)
    ensure(status == 0, error)
    ensure(_demand(json.loads(output)["binders"]) == [("n", 4, 0)], "wrong published application bound")
    status, output, error = _source_command(source, "Specialize")
    ensure(status == 1 and not output and "explicit @ NatExact(n) allowance" in error, error)

    with tempfile.TemporaryDirectory(prefix="holdfast-bounded-source-controls-") as temporary:
        directory = Path(temporary)
        changed = directory / source.name
        for declaration, original, replacement, failure in (
            ("Specialize", b"Nat size @ NatBound(0)", b"Nat size @ NatExact(0)", "explicit @ NatBound(n) allowance"),
            ("Specialize", b"items @ NatBound(2)", b"items @ NatBound(0)", "bounded computation demand"),
            ("ScalePublishedBound", b"=> x)(n + n)", b"=> x + x + x)(n + n)", "bounded computation demand"),
            ("ScalePublishedBound", b"Nat n @ NatBound(4)", b"Nat n @ NatBound(3)", "bounded computation demand"),
        ):
            ensure(raw.count(original) == 1, f"source control does not identify one occurrence: {original!r}")
            changed.write_bytes(raw.replace(original, replacement))
            status, output, error = _source_command(changed, declaration, *domain)
            ensure(status == 1 and not output and failure in error, error)

        changed.write_bytes(raw.replace(b"NatBound", b"NatExact"))
        status, output, error = _source_command(changed, "Specialize")
        ensure(status == 1 and not output and "exact computation demand" in error, error)
        verify_source_certificate(directory, result["kernel_sha256"], result["gallina"],
                                  "source_check_core_sub_sound")


def _type_identity_source_replay() -> None:
    source = TOOLS / "tests" / "fixtures" / "graded-type-identity.hf"
    raw = source.read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory(prefix="holdfast-graded-type-identity-") as temporary:
        directory = Path(temporary)
        candidate = directory / source.name
        proof = directory / "Generated.v"
        for domain in ("NatExact", "NatBound"):
            text = raw.replace("NatExact", domain)
            candidate.write_text(text, encoding="utf-8")

            status, output, error = _source_command(candidate, "Identity", "--domain", domain)
            ensure(status == 0, error)
            id_report = json.loads(output)
            a, x = id_report["binders"]
            ensure(_demand([a, x]) == [("a", 0, 2), ("x", 1, 0)], f"wrong Identity demands: {id_report}")
            a_row = [{"name": "a", "uses": 1, "span": a["span"]}]
            ensure(x["annotation_type_uses"] == id_report["result_type_uses"] == a_row,
                   "type-valued identity lost type dependency rows")

            status, output, error = _source_command(candidate, "KeepDouble", "--domain", domain)
            ensure(status == 0, error)
            keep_report = json.loads(output)
            n, values = keep_report["binders"]
            ensure(_demand([n, values]) == [("n", 0, 4), ("values", 1, 0)],
                   f"wrong KeepDouble demands: {keep_report}")
            n_row = [{"name": "n", "uses": 2, "span": n["span"]}]
            ensure(values["annotation_type_uses"] == keep_report["result_type_uses"] == n_row,
                   "type-identity specialization lost vector dependency rows")
            ensure(keep_report["dependencies"] == ["Identity"], "KeepDouble lost Identity dependency")

            status, output, error = _source_command(candidate, "Relay", "--domain", domain)
            ensure(status == 0, error)
            relay_report = json.loads(output)
            ensure(_demand(relay_report["binders"]) == [("a", 0, 2), ("x", 1, 0)],
                   f"wrong Relay demands: {relay_report}")

            status, gallina, error = _elaborate_command(candidate)
            ensure(status == 0 and all(f"Graded replay {name} {domain}: SHA256" in gallina
                                       for name in ("Identity", "KeepDouble", "Relay")), error)
            unit_text, _ = rocq_cache.use_cached_prelude(gallina + """
Import HoldFast_GradedTypeIdentity.
Theorem keep_double_returns_values : forall n (values : holdfast_Vec nat (n + n)),
  holdfast_d1_KeepDouble n values = values.
Proof. reflexivity. Qed.
Print Assumptions keep_double_returns_values.
""", directory)
            proof.write_text(unit_text, encoding="utf-8")
            kernel = _compile_rocq(directory, proof.name, timeout=30)
            solver_ledger.audit(kernel.stdout, 1, f"GradedTypeIdentity_{domain}", ())

        for declaration, original, replacement, failure in (
            ("KeepDouble", "Identity(type Vec<Nat, (n + n)>, values)", "Identity(type Type, values)", "declared dependent type"),
            ("Identity", "Type a @ NatExact(0)", "Type a @ NatExact(1)", "exact computation demand"),
            ("Identity", "a x @ NatExact(1)", "a x @ NatExact(2)", "exact computation demand"),
            ("KeepDouble", "Identity(type Vec<Nat, (n + n)>, values)", "Identity(type Vec<Nat, n>, values)",
             "declared dependent type"),
            ("KeepDouble", "public definition Vec<Nat, (n + n)> KeepDouble",
             "public definition Vec<Nat, n> KeepDouble", "declared dependent type"),
        ):
            ensure(original in raw, f"missing type-identity control: {original!r}")
            candidate.write_text(raw.replace(original, replacement), encoding="utf-8")
            status, output, error = _source_command(candidate, declaration)
            ensure(status == 1 and not output and ": grade: " in error and failure in error, error)

        verify_source_certificate(directory, keep_report["kernel_sha256"], keep_report["gallina"],
                                  "source_check_core_sub_sound")


def _support_cache_controls() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-graded-support-cache-") as temporary:
        base = Path(temporary)
        cache = base / "cache"
        sources = [
            ("Parent.v", b"Definition parent := 0.\n"),
            ("Child.v", b"Require Import Parent.\nDefinition child := parent.\n"),
            ("Independent.v", b"Definition independent := 1.\n"),
        ]
        compiled_calls: list[str] = []

        def fake_rocq(_compiler: list[str], directory: Path, name: str) -> subprocess.CompletedProcess[str]:
            compiled_calls.append(name)
            content = (directory / name).read_bytes()
            if name == "Child.v":
                content += (directory / "Parent.vo").read_bytes()
            (directory / f"{Path(name).stem}.vo").write_bytes(b"vo:" + content)
            return subprocess.CompletedProcess(["rocq"], 0, "", "")

        def materialize(name: str) -> Path:
            directory = base / name
            directory.mkdir()
            rocq_cache.materialize_units(
                directory, sources, compiler=["rocq", "c"], cache_dir=cache,
                compiler_digest="c" * 64, compile_fn=fake_rocq,
            )
            return directory

        cold = materialize("cold")
        ensure(sorted(compiled_calls) == sorted(name for name, _ in sources)
               and all((cold / f"{Path(name).stem}.vo").is_file() for name, _ in sources),
               "cold support build did not compile and materialize the proof graph")
        child = (cold / "Child.vo").read_bytes()
        compiled_calls.clear()
        warm = materialize("warm")
        ensure(not compiled_calls and (warm / "Child.vo").read_bytes() == child,
               "warm support hit recompiled unchanged .v files")

        parent_entry = next(entry for entry in cache.iterdir() if entry.is_dir() and
                            set(json.loads((entry / "receipt.json").read_bytes())["vo_sha256"]) == {"Parent.vo"})
        (parent_entry / "Parent.vo").write_bytes(b"corrupted")
        repaired = materialize("repaired")
        ensure(compiled_calls == ["Parent.v"] and (repaired / "Parent.vo").read_bytes() == (cold / "Parent.vo").read_bytes()
               and (repaired / "Child.vo").read_bytes() == child,
               "corrupted cached .vo was not repaired independently")

        compiled_calls.clear()
        sources[0] = ("Parent.v", b"Definition parent := 2.\n")
        changed = materialize("changed")
        ensure(compiled_calls == ["Parent.v", "Child.v"] and (changed / "Child.vo").read_bytes() != child,
               "support source edit did not invalidate exactly the affected units")

        compiled_calls.clear()
        sources[0] = ("Parent.v", b"Definition parent := 3.\n")
        sources.reverse()
        with patch.object(rocq_cache, "inner_worker_budget", return_value=1):
            serial = materialize("serial")
        ensure(compiled_calls == ["Parent.v", "Child.v"] and (serial / "Child.vo").read_bytes() != child,
               "serial support build did not respect dependency order")


def _type_grades_and_presence_replay() -> None:
    source = TOOLS / "tests" / "fixtures" / "graded-type-grades.hf"
    raw = source.read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory(prefix="holdfast-graded-type-grades-") as temporary:
        directory = Path(temporary)
        candidate = directory / source.name
        proof = directory / "Generated.v"

        status, output, error = _source_command(source, "KeepDouble")
        ensure(status == 0, error)
        report = json.loads(output)
        ensure(_demand(report["binders"]) == [("n", 0, 4), ("values", 1, 0)], f"wrong KeepDouble grades: {report}")

        status, output, error = _source_command(source, "ShareLength")
        ensure(status == 0, error)
        shared = json.loads(output)
        ensure(_demand(shared["binders"]) == [("n", 0, 6), ("left", 1, 0), ("right", 0, 0)],
               f"wrong ShareLength grades: {shared}")

        status, gallina, error = _elaborate_command(source)
        ensure(status == 0 and all(f"Graded replay {name} NatExact: SHA256" in gallina
                                   for name in ("Identity", "KeepDouble", "Relay", "ShareLength")), error)
        unit_text, _ = rocq_cache.use_cached_prelude(gallina + """
Import HoldFast_GradedTypeGrades.
Theorem keep_double_id : forall n (values : holdfast_Vec nat (n + n)),
  holdfast_d1_KeepDouble n values = values.
Proof. reflexivity. Qed.
Print Assumptions keep_double_id.
""", directory)
        proof.write_text(unit_text, encoding="utf-8")
        kernel = _compile_rocq(directory, proof.name, timeout=30)
        solver_ledger.audit(kernel.stdout, 1, "GradedTypeGrades", ())

        for original, replacement, failure in (
            ("Type a @ NatExact(0, 2)", "Type a @ NatExact(0, 1)", "fails exact type-use demand"),
            ("Type a @ NatExact(0, 2)", "Type a @ NatExact(0, 3)", "fails exact type-use demand"),
            ("a x @ NatExact(1, 0)", "a x @ NatExact(1, 1)", "fails exact type-use demand"),
            ("Nat n @ NatExact(0, 4)", "Nat n @ NatExact(0, 2)", "fails exact type-use demand"),
            ("Nat n @ NatExact(0, 6)", "Nat n @ NatExact(0, 4)", "fails exact type-use demand"),
        ):
            ensure(original in raw, f"missing (s, r) control: {original!r}")
            candidate.write_text(raw.replace(original, replacement), encoding="utf-8")
            status, output, error = _elaborate_command(candidate)
            ensure(status == 1 and not output and failure in error, error)

        bounded = raw.replace("NatExact(0, 4)", "NatBound(0, 5)").replace("NatExact", "NatBound")
        candidate.write_text(bounded, encoding="utf-8")
        status, output, error = _source_command(candidate, "KeepDouble", "--domain", "NatBound")
        ensure(status == 0, error)
        candidate.write_text(bounded.replace("NatBound(0, 5)", "NatBound(0, 3)"), encoding="utf-8")
        status, output, error = _source_command(candidate, "KeepDouble", "--domain", "NatBound")
        ensure(status == 1 and not output and "fails bounded type-use demand" in error, error)

        presence = (
            raw.replace("NatExact(0, 2)", "Presence(0, 1)")
            .replace("NatExact(0, 4)", "Presence(0, 1)")
            .replace("NatExact(0, 6)", "Presence(0, 1)")
            .replace("NatExact", "Presence")
        )
        candidate.write_text(presence, encoding="utf-8")
        status, output, error = _source_command(candidate, "KeepDouble", "--domain", "Presence")
        ensure(status == 0, error)
        presence_report = json.loads(output)
        ensure(presence_report["domain"] == "Presence", "wrong Presence domain in report")
        verify_source_certificate(directory, presence_report["kernel_sha256"], presence_report["gallina"],
                                  "source_check_core_sub_sound")

        candidate.write_text(presence.replace("Nat n @ Presence(0, 1)", "Nat n @ Presence(0, 0)", 1), encoding="utf-8")
        status, output, error = _source_command(candidate, "KeepDouble", "--domain", "Presence")
        ensure(status == 1 and not output and "fails presence type-use demand" in error, error)

        let_ok = ("module LetTypeGrade;\n"
                  "definition Nat Good(Nat n @ NatExact(1, 0)) => let Nat x @ NatExact(1, 0) = n in x;\n")
        candidate.write_text(let_ok, encoding="utf-8")
        status, output, error = _source_command(candidate, "Good")
        ensure(status == 0, error)

        let_bad_type = ("module LetTypeGrade;\n"
                        "definition Nat BadType(Nat n @ NatExact(1, 0)) => let Nat x @ NatExact(1, 1) = n in x;\n")
        candidate.write_text(let_bad_type, encoding="utf-8")
        status, output, error = _source_command(candidate, "BadType")
        ensure(status == 1 and not output and "fails exact type-use demand" in error, error)


def _branch_diagnostics() -> None:
    protocol = _SurfaceSyntaxDecoder(b"module M;\n")
    definition = Mock(source={"span": [0, 6]})
    for tag, reason in ((0, "computation demand"), (1, "type-use demand"),
                        (2, "computation demand"), (3, "natural-index demand")):
        with raises(HoldFastError) as mismatch:
            graded_replay._raise_decoded_grade_error(
                protocol, definition, ("ErrBranchMismatch", tag), GradeDomain.EXACT,
            )
        ensure(f"fails exact {reason} in branch checking" in mismatch.exception.message,
               f"wrong branch demand: {mismatch.exception}")
    q = GVar("q", 0)
    demand = GMul(GLit(2), GAdd(q, GLit(1)))
    ensure(graded_replay._symbolic_relation(demand, q, GradeDomain.BOUND, True) == " (required 2 * (q + 1) = q)",
           "exact agreement in a bounded domain lost its relation or parentheses")
    for _ in range(10):
        demand = GMul(demand, demand)
    ensure(not graded_replay._symbolic_relation(demand, q, GradeDomain.EXACT, False),
           "a large grade expression escaped the display budget")


def _index_branch_demand() -> None:
    source = """module IndexBranches;
union Choice { Left(Nat value); Right(Nat value); }
public definition Nat Ignore(
    Choice item @ NatExact(0),
    Nat size @ NatExact(0),
    Vec<Nat, (match (item) { Left(n) => size, Right(n) => size, })> samples @ NatExact(0)
) => 0;
"""
    with tempfile.TemporaryDirectory(prefix="holdfast-index-branches-") as temporary:
        candidate = Path(temporary) / "IndexBranches.hf"
        candidate.write_text(source, encoding="utf-8")
        status, output, error = _source_command(candidate, "Ignore")
        ensure(status == 0 and bool(output), error)
        candidate.write_text(source.replace("Right(n) => size", "Right(n) => 0"), encoding="utf-8")
        status, output, error = _source_command(candidate, "Ignore")
        ensure(status == 1 and not output and "fails exact natural-index demand in branch checking" in error,
               error)


def _symbolic_bound_branches() -> None:
    source = """module GradedBranches;

public definition Nat Apply<grade q : NatBound, grade r : NatBound>(
    bool first @ NatBound(1),
    Fn(Nat value @ q) -> Nat left @ NatBound(1),
    Fn(Nat value @ r) -> Nat right @ NatBound(1),
    Nat sample @ NatBound(q + r)
) => if (first) left(sample) else right(sample);
"""
    with tempfile.TemporaryDirectory(prefix="holdfast-graded-branches-") as temporary:
        directory = Path(temporary)
        candidate = directory / "GradedBranches.hf"
        candidate.write_text(source, encoding="utf-8")
        status, output, error = _source_command(candidate, "Apply", "--domain", "NatBound")
        ensure(status == 0, error)
        report = json.loads(output)
        ensure("BoundMax" in report["gallina"], "symbolic replay lost the branch maximum")
        ensure(report["sample_grades"] == {"q": 1, "r": 1} and report["binders"][-1]["allowance"] == 2,
               "symbolic bounds lost their sample valuation")
        verify_source_certificate(directory, report["kernel_sha256"], report["gallina"], "source_check_core_sub_sound")
        status, output, error = _elaborate_command(candidate)
        ensure(status == 0 and bool(output), error)

        weakened = source.replace("NatBound(q + r)", "NatBound(q)")
        reversed_branches = weakened.replace("left(sample) else right(sample)", "right(sample) else left(sample)")
        for body, demand in ((weakened, "max(q, r)"), (reversed_branches, "max(r, q)")):
            candidate.write_text(body, encoding="utf-8")
            for status, output, error in (_elaborate_command(candidate),
                                          _source_command(candidate, "Apply", "--domain", "NatBound")):
                ensure(status == 1 and not output and
                       ":7:5: grade: binder 'sample' fails symbolic bounded computation demand" in error
                       and f"(required {demand} <= q)" in error, error)


def _symbolic_bound_comparison_budget() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-graded-branch-budget-") as temporary:
        candidate = Path(temporary) / "BranchBudget.hf"
        for count in (8, 9):
            result = ", ".join(["Nat"] * count)
            body = ", ".join(["if (first) left(sample) else right(sample)"] * count)
            candidate.write_text(f"""module BranchBudget;

public definition ({result}) Apply<grade q : NatBound, grade r : NatBound>(
    bool first @ NatBound({count}),
    Fn(Nat value @ q) -> Nat left @ NatBound({count}),
    Fn(Nat value @ r) -> Nat right @ NatBound({count}),
    Nat sample @ NatBound({count} * (q + r))
) => ({body});
""", encoding="utf-8")
            status, output, error = _source_command(candidate, "Apply", "--domain", "NatBound")
            if count == 8:
                ensure(status == 0 and bool(output), error)
            else:
                ensure(status == 1 and not output and
                       ":7:5: grade: binder 'sample' has an unresolved symbolic bounded computation demand" in error
                       and "branch comparison budget of 256 polynomial pairs exceeded" in error, error)
                session = diagnostic_session.DiagnosticSession()
                session.update_document(candidate.read_bytes())
                checked = session.check_current(TOOLS.parent, replay_rocq=False)
                ensure(checked.status == "pending-budget-exhausted" and not checked.certificates
                       and len(checked.goals) == 1 and checked.goals[0].reason == "budget-exhausted"
                       and "256 polynomial pairs" in (checked.goals[0].hit_limit or ""),
                       f"the diagnostic session lost the graded comparison limit: {checked}")


def _symbolic_exact_branches() -> None:
    source = """module GradedExactBranches;

public definition (Nat, Nat) Apply<grade q : NatExact, grade r : NatExact>(
    bool first @ NatExact(1),
    Fn(Nat value @ (q + r)) -> Nat left @ NatExact(1),
    Fn(Nat value @ (r + q)) -> Nat right @ NatExact(1),
    Nat sample @ NatExact(q + r)
) => if (first) (left(sample), right(0)) else (left(0), right(sample));
"""
    with tempfile.TemporaryDirectory(prefix="holdfast-exact-branches-") as temporary:
        candidate = Path(temporary) / "GradedExactBranches.hf"
        candidate.write_text(source, encoding="utf-8")
        for status, output, error in (_source_command(candidate, "Apply"), _elaborate_command(candidate)):
            ensure(status == 0 and bool(output), error)

        candidate.write_text(source.replace("@ (r + q)", "@ (q + q)"), encoding="utf-8")
        for status, output, error in (_source_command(candidate, "Apply"), _elaborate_command(candidate)):
            ensure(status == 1 and not output and
                   ":7:5: grade: binder 'sample' fails symbolic exact computation branch demand" in error
                   and "(required q + r = q + q)" in error, error)


def _nested_symbolic_binders() -> None:
    source = """module NestedGrades;
union Choice { Left(Nat value); Right(Nat value); }
public definition Nat Choose<grade q : NatBound>(
    bool first @ NatBound(1), Nat original @ NatBound(q + 1)
) => if (first) (let Nat local @ NatBound(q + 1) = original in local) else 0;
public definition Nat Read<grade q : NatBound>(Choice item @ NatBound(q + 1)) =>
    match (item) {
        Left(value) => (let Nat selected @ NatBound(q + 1) = value in selected),
        Right(value) => value,
    };
public definition Fn(Nat value @ q) -> Nat Callback<grade q : NatBound>(
    bool first @ NatBound(1), Fn(Nat arg @ q) -> Nat service @ NatBound(1)
) => if (first) ((Nat inner @ q) => service(inner))
     else ((Nat other @ q) => service(other));
"""
    with tempfile.TemporaryDirectory(prefix="holdfast-nested-grades-") as temporary:
        directory = Path(temporary)
        candidate = directory / "NestedGrades.hf"
        for definition, before, after, site in (
            ("Choose", "local @ NatBound(q + 1)", "local @ q", ":5:18: grade: binder 'local'"),
            ("Read", "selected @ NatBound(q + 1)", "selected @ q", ":8:25: grade: binder 'selected'"),
            ("Callback", "=> service(inner)", "=> service(0) + inner", ":13:19: grade: binder 'inner'"),
        ):
            candidate.write_text(source, encoding="utf-8")
            status, output, error = _source_command(candidate, definition, "--domain", "NatBound")
            ensure(status == 0, error)
            report = json.loads(output)
            verify_source_certificate(directory, report["kernel_sha256"], report["gallina"], "source_check_core_sub_sound")
            status, output, error = _elaborate_command(candidate)
            ensure(status == 0 and bool(output), error)

            candidate.write_text(source.replace(before, after, 1), encoding="utf-8")
            for status, output, error in (_elaborate_command(candidate),
                                          _source_command(candidate, definition, "--domain", "NatBound")):
                ensure(status == 1 and not output and
                       f"{site} fails symbolic bounded computation demand" in error, error)


def _symbolic_box_payload() -> None:
    source = """module SymbolicBox;
record Box<T, grade q : NatBound>(T Value @ q);
public definition Nat Read<grade q : NatBound>(Box<Nat, (q + 1)> packed @ NatBound(1)) =>
    match (packed) { Box(inner) => inner, };
public definition Fn(Vec<Nat, (packed.Value)> values @ NatBound(1)) -> Vec<Nat, (packed.Value)>
Open<grade q : NatBound>(Box<Nat, q> packed @ NatBound(1)) =>
    match (packed) as whole : Fn(Vec<Nat, (whole.Value)> values @ NatBound(1)) -> Vec<Nat, (whole.Value)> {
        Box(n) => (Vec<Nat, (Box<Nat, q>(n).Value)> values @ NatBound(1)) => values,
    };
public definition Nat Project<grade q : NatBound>(Box<Nat, (1 + q)> packed @ NatBound(1)) =>
    packed.Value;
"""
    with tempfile.TemporaryDirectory(prefix="holdfast-symbolic-box-") as temporary:
        directory = Path(temporary)
        candidate = directory / "SymbolicBox.hf"
        for definition, before, after, diagnostic in (
            ("Read", "Box<Nat, (q + 1)>", "Box<Nat, q>", ":4:26: grade: binder 'inner' fails symbolic bounded computation"),
            ("Open", "Box<Nat, q>(n)", "Box<Nat, 1>(n)", ":8:13: grade: binder 'n' fails symbolic bounded type"),
            ("Project", "Box<Nat, (1 + q)>", "Box<Nat, q>", ":11:5: grade: binder 'Value' fails symbolic bounded computation"),
        ):
            candidate.write_text(source, encoding="utf-8")
            status, output, error = _source_command(candidate, definition, "--domain", "NatBound")
            ensure(status == 0, error)
            report = json.loads(output)
            verify_source_certificate(directory, report["kernel_sha256"], report["gallina"], "source_check_core_sub_sound")
            status, output, error = _elaborate_command(candidate)
            ensure(status == 0 and bool(output), error)

            candidate.write_text(source.replace(before, after, 1), encoding="utf-8")
            for status, output, error in (_elaborate_command(candidate),
                                          _source_command(candidate, definition, "--domain", "NatBound")):
                ensure(status == 1 and not output and f"{diagnostic} demand verification" in error, error)


def _symbolic_pair_and_record_payloads() -> None:
    pair = """module SymbolicPair;
public definition Nat Read<grade q : NatExact>(
    (Nat, Nat) pair @ q, Fn(Nat arg @ q) -> Nat invoke @ NatExact(2)
) => let (left, right) = pair in invoke(left) + invoke(right);
"""
    record = """module SymbolicRecord;
record Packed<grade q : NatBound>(Nat Value @ NatBound(q + 1));
public definition Nat Read<grade q : NatBound>(Packed<q> input @ NatBound(1)) =>
    match (input) { Packed(inner) => inner, };
"""
    with tempfile.TemporaryDirectory(prefix="holdfast-symbolic-payloads-") as temporary:
        directory = Path(temporary)
        for module, source, domain, before, after, diagnostic in (
            ("SymbolicPair", pair, "NatExact", "invoke(right)", "invoke(0) + right", "binder 'right' fails symbolic exact"),
            ("SymbolicRecord", record, "NatBound", "NatBound(q + 1)", "q", "binder 'inner' fails symbolic bounded"),
        ):
            candidate = directory / f"{module}.hf"
            candidate.write_text(source, encoding="utf-8")
            status, output, error = _source_command(candidate, "Read", "--domain", domain)
            ensure(status == 0, error)
            report = json.loads(output)
            soundness = "source_check_core_sound" if domain == "NatExact" else "source_check_core_sub_sound"
            verify_source_certificate(directory, report["kernel_sha256"], report["gallina"], soundness)
            status, output, error = _elaborate_command(candidate)
            ensure(status == 0 and bool(output), error)

            candidate.write_text(source.replace(before, after, 1), encoding="utf-8")
            for status, output, error in (_elaborate_command(candidate), _source_command(candidate, "Read", "--domain", domain)):
                ensure(status == 1 and not output and f"{diagnostic} computation demand" in error, error)


def _generic_record_grade_substitution() -> None:
    source = """module GenericRecordGrades;
record Packed<grade q : NatBound>(Nat Value @ NatBound(q + 1));
record PairBox<grade a : NatBound, grade b : NatBound>(Nat Left @ NatBound(a + 1), Nat Right @ NatBound(b));
public definition Packed<2> MakeConcrete(Nat x @ NatBound(3)) => Packed<2>(x);
public definition Nat ReadMatchConcrete(Packed<2> input @ NatBound(1)) =>
    match (input) { Packed(inner) => inner + inner + inner, };
public definition Nat ReadLetConcrete(Packed<2> input @ NatBound(1)) =>
    let Packed(inner) = input in inner + inner + inner;
public definition Nat ReadMatchSymbolic<grade q : NatBound, grade r : NatBound>(
    Packed<r> input @ NatBound(1)
) => match (input) { Packed(inner) => inner, };
public definition Nat ReadLetSymbolic<grade q : NatBound, grade r : NatBound>(
    PairBox<r, q> pair @ NatBound(1)
) => let PairBox(left, right) = pair in left;
"""
    reduced_match = """module GenericRecordReducedMatch;
record Reduced<grade q : NatBound>(Nat Value @ q);
public definition Nat ReadMatchReduced<grade q : NatBound, grade r : NatBound>(
    Reduced<r> input @ NatBound(1)
) => match (input) { Reduced(inner) => inner, };
"""
    reduced_let = """module GenericRecordReducedLet;
record Reduced<grade q : NatBound>(Nat Value @ q);
public definition Nat ReadLetReduced<grade q : NatBound, grade r : NatBound>(
    Reduced<r> input @ NatBound(1)
) => let Reduced(inner) = input in inner;
"""
    with tempfile.TemporaryDirectory(prefix="holdfast-generic-record-grades-") as temporary:
        directory = Path(temporary)
        candidate = directory / "GenericRecordGrades.hf"
        candidate.write_text(source, encoding="utf-8")
        for decl in ("MakeConcrete", "ReadMatchConcrete", "ReadLetConcrete", "ReadMatchSymbolic", "ReadLetSymbolic"):
            status, output, error = _source_command(candidate, decl, "--domain", "NatBound")
            ensure(status == 0, f"{decl}: {error}")
            report = json.loads(output)
            verify_source_certificate(directory, report["kernel_sha256"], report["gallina"],
                                      "source_check_core_sub_sound")
        status, output, error = _elaborate_command(candidate)
        ensure(status == 0 and bool(output), error)

        for decl, before, after, diagnostic in (
            ("MakeConcrete", "Nat x @ NatBound(3)", "Nat x @ NatBound(2)",
             ":4:42: grade: binder 'x' fails bounded computation demand (expected 2, got 3)"),
            ("ReadMatchConcrete", "ReadMatchConcrete(Packed<2> input", "ReadMatchConcrete(Packed<1> input",
             ":5:1: grade: term fails bounded computation demand (expected 2, got 3)"),
            ("ReadLetConcrete", "ReadLetConcrete(Packed<2> input", "ReadLetConcrete(Packed<1> input",
             ":7:1: grade: term fails bounded computation demand (expected 2, got 3)"),
            ("ReadMatchSymbolic", "Packed<r> input @ NatBound(1)\n) => match (input) { Packed(inner) => inner, };",
             "Packed<r> input @ NatBound(1)\n) => match (input) { Packed(inner) => inner + inner, };",
             ":11:29: grade: binder 'inner' fails symbolic bounded computation demand verification"),
            ("ReadLetSymbolic", "in left;", "in left + right;",
             ":14:24: grade: binder 'right' fails symbolic bounded computation demand verification"),
        ):
            ensure(before in source, f"missing generic record control: {before!r}")
            candidate.write_text(source.replace(before, after, 1), encoding="utf-8")
            for status, output, error in (_source_command(candidate, decl, "--domain", "NatBound"),
                                          _elaborate_command(candidate)):
                ensure(status == 1 and not output and diagnostic in error, f"{decl}: {error}")

        for decl, red_src, col in (("ReadMatchReduced", reduced_match, 30), ("ReadLetReduced", reduced_let, 18)):
            candidate.write_text(red_src, encoding="utf-8")
            for status, output, error in (_source_command(candidate, decl, "--domain", "NatBound"),
                                          _elaborate_command(candidate)):
                ensure(status == 1 and not output
                       and f":5:{col}: grade: binder 'inner' fails symbolic bounded computation demand verification"
                       in error, f"{decl}: {error}")


def _domains_and_grade_polymorphism() -> None:
    dom_poly = TOOLS / "tests" / "fixtures" / "graded-domains-polymorphism.hf"
    ind_fam = TOOLS / "tests" / "fixtures" / "graded-inductive-families.hf"

    for decl, extra in (
        ("UseTiny", ()),
        ("NestedMul", ()),
        ("PromoteNested", ()),
        ("PromAdd", ()),
        ("MixedPoly", ()),
        ("InferLocal", ("--infer-grades",)),
    ):
        status, output, error = _source_command(dom_poly, decl, *extra)
        ensure(status == 0, f"{decl}: {error}")
        report = json.loads(output)
        ensure(report["status"] == "checked" and report["scope"] == "graded-core-source", f"wrong status/scope for {decl}: {report}")
        if decl == "UseTiny":
            ensure(report["domain"] == "TinyNat", f"expected TinyNat domain: {report['domain']}")
        if decl == "InferLocal":
            ensure(bool(report.get("inferred_grades")), f"expected inferred_grades metadata: {report}")

    with tempfile.TemporaryDirectory(prefix="holdfast-domains-cli-") as temporary:
        directory = Path(temporary)
        invalid_flatten = directory / "InvalidFlatten.hf"
        invalid_flatten.write_text("""module InvalidFlatten;
record Box<T, grade q : NatExact>(T Value @ NatExact(q));
public definition Box<T, (q * r)> NestedMul<T, grade q : NatExact, grade r : NatExact>(
    Box<Box<T, r>, q> bb @ NatExact(1)
) => match (bb) {
    Box(inner) => match (inner) {
        Box(v) => Box<T, (q * r)>(v),
    },
};
""", encoding="utf-8")
        for status, output, error in (_elaborate_command(invalid_flatten), _source_command(invalid_flatten, "NestedMul")):
            ensure(status == 1 and not output and "binder 'v' fails symbolic exact computation demand" in error, error)

        # Standalone Linear / Affine / SecurityLoHi checks
        for name, dom, body in (
            ("LinId", "Linear", "definition Nat LinId(Nat x @ Linear(LOne)) => x;\n"),
            ("AffDrop", "Affine", "definition Nat AffDrop(Nat x @ Affine(AOne), Nat y @ Affine(AZero)) => x;\n"),
            ("SecHi", "SecurityLoHi", "definition Nat SecHi(Nat lo @ SecurityLoHi(Lo), Nat hi @ SecurityLoHi(Hi)) => hi;\n"),
        ):
            p = directory / f"{name}.hf"
            p.write_text(f"module {name};\n{body}", encoding="utf-8")
            st, out, err = _source_command(p, name, "--domain", dom)
            ensure(st == 0 and json.loads(out)["domain"] == dom, f"{name}/{dom}: {err}")

        # Negative exact per-binder span diagnostic + `@ _` residual failure
        bad_demand = directory / "BadBinder.hf"
        bad_demand.write_text(
            "module BadBinder;\ndefinition Nat F(Nat x @ NatExact(2), Nat y @ NatExact(1)) => x + y;\n",
            encoding="utf-8",
        )
        st, out, err = _source_command(bad_demand, "F")
        ensure(st == 1 and not out and ":2:18: grade: binder 'x' fails exact computation demand (expected 2, got 1)" in err, err)

        bad_hole = directory / "BadHole.hf"
        bad_hole.write_text(
            "module BadHole;\ndefinition Nat F(Nat x @ NatExact(1)) => let y @ _ = x in y + y;\n",
            encoding="utf-8",
        )
        st, out, err = _source_command(bad_hole, "F", "--infer-grades")
        ensure(st == 1 and not out and ":2:18: grade: binder 'x'" in err, err)

        offset = directory / "GradeOffset.hf"
        offset.write_text("""module GradeOffset;
definition Nat InferOffset(Nat x @ _, Nat marker @ NatBound(0)) =>
    let y @ _ = x in y + y + x;
""", encoding="utf-8")
        st, out, err = _source_command(offset, "InferOffset", "--infer-grades", "--domain", "NatBound")
        ensure(st == 0, err)
        report = json.loads(out)
        ensure(report["binders"][0]["computation"] == 3
               and sorted(report["inferred_grades"]["solution"].values()) == ["2", "3"],
               f"expected inferred local grade 2 and parameter grade 3: {report}")
        st, out, err = _elaborate_command(offset, "--infer-grades")
        ensure(st == 0 and "holdfast_erased_InferOffset_correspondence" in out, err)

        offset.write_text("""module GradeOffset;
definition Nat InferOffset(Nat root @ NatBound(2)) =>
    let x @ _ = root in let y @ _ = x in y + y + x;
""", encoding="utf-8")
        for st, out, err in (_source_command(offset, "InferOffset", "--infer-grades", "--domain", "NatBound"),
                             _elaborate_command(offset, "--infer-grades")):
            ensure(st == 1 and not out and "binder 'root' fails bounded computation demand (expected 2, got 3)" in err,
                   err)

        # Elaborate graded-domains-polymorphism.hf with --infer-grades and compile in Rocq with erasure audit
        out_io, err_io = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out_io), contextlib.redirect_stderr(err_io):
            st = parser_main(["elaborate", str(dom_poly), "--infer-grades"])
        ensure(st == 0, err_io.getvalue())
        gallina_poly = out_io.getvalue()
        ensure("_erased_UseTiny_correspondence" in gallina_poly and "_erased_InferLocal_correspondence" in gallina_poly,
               "missing CBV erasure correspondence in elaborated Gallina")
        poly_text, _ = rocq_cache.use_cached_prelude(
            gallina_poly + "\nImport HoldFast_GradedDomainsPoly.\n"
            "Print Assumptions holdfast_d25_erased_UseTiny_correspondence.\n"
            if "holdfast_d25_erased_UseTiny_correspondence" in gallina_poly else
            gallina_poly + "\nImport HoldFast_GradedDomainsPoly.\n"
            + "\n".join(
                f"Print Assumptions {line.split()[1]}."
                for line in gallina_poly.splitlines()
                if line.startswith("Theorem ") and "_erased_" in line and "_correspondence" in line
            ) + "\n",
            directory,
        )
        poly_v = directory / "PolyCheck.v"
        poly_v.write_text(poly_text, encoding="utf-8")
        erased_count = sum(
            1 for line in gallina_poly.splitlines()
            if line.startswith("Theorem ") and "_erased_" in line and "_correspondence" in line
        )
        ensure(erased_count >= 5, f"expected >= 5 CBV erasure correspondence theorems, got {erased_count}")
        rc = _compile_rocq(directory, poly_v.name, timeout=60)
        solver_ledger.audit(rc.stdout, erased_count, "GradedDomainsPoly CBV erasure", ())

        # Elaborate graded-inductive-families.hf (GFin & MyVec) and compile in Rocq
        st_i, out_i, err_i = _elaborate_command(ind_fam)
        ensure(st_i == 0, err_i)
        ind_text, _ = rocq_cache.use_cached_prelude(out_i, directory)
        ind_v = directory / "IndCheck.v"
        ind_v.write_text(ind_text, encoding="utf-8")
        _compile_rocq(directory, ind_v.name, timeout=60)

        # CLI derive-combinator & synthesize-graded with --verify-rocq
        for cli_args in (
            ["derive-combinator", "dist_pair", "--domain", "NatExact", "--verify-rocq"],
            ["derive-combinator", "flatten_box", "--domain", "NatBound", "--verify-rocq"],
            ["derive-combinator", "cross_mode", "--domain", "NatExact", "--payload-type", "Nat", "--verify-rocq"],
            ["synthesize-graded", "--goal", "Nat", "--var", "x:Nat@1", "--example", "0->1", "--example", "2->3", "--verify-rocq"],
        ):
            o, e = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e):
                cst = parser_main(cli_args)
            ensure(cst == 0, e.getvalue())
            cjson = json.loads(o.getvalue())
            ensure(cjson["status"] in {"derived", "synthesized"} and "gallina" in cjson, f"bad CLI JSON: {cjson}")


def _zero_type_use_skip_agreement() -> None:
    source = _MULTI_BINDER.read_bytes()
    root = TOOLS.parent
    with hf_parser.cached_build(root) as compiled:
        parsed = hf_parser.parse_source(compiled, source, surface=True)

    res_skip, elab_skip = hf_elaborate._checked_elaboration(source, parsed, enable_zero_type_use_skip=True)
    res_noskip, elab_noskip = hf_elaborate._checked_elaboration(source, parsed, enable_zero_type_use_skip=False)

    ensure(res_skip.gallina == res_noskip.gallina,
           "Q25cb zero-type-use skipping changed the elaborated Gallina output")
    ensure(elab_skip.substitute_skips > 0,
           f"expected substitute_skips > 0 on multi-binder fixture, got {elab_skip.substitute_skips}")
    ensure(elab_skip.substitute_calls < elab_noskip.substitute_calls,
           f"expected fewer substitute() calls with skipping ({elab_skip.substitute_calls} vs {elab_noskip.substitute_calls})")
    ensure("erased_dead=4" in res_skip.gallina and "_erased_CombineStageC_correspondence" in res_skip.gallina,
           "expected CombineStageC dead-binder CBV erasure in Gallina")

    with tempfile.TemporaryDirectory(prefix="holdfast-q25cb-") as temporary:
        directory = Path(temporary)
        corresp = [
            line.split()[1] for line in res_skip.gallina.splitlines()
            if line.startswith("Theorem ") and "_erased_" in line and "_correspondence" in line
        ]
        v_text, _ = rocq_cache.use_cached_prelude(
            res_skip.gallina + "\nImport HoldFast_GradedMultiBinder.\n"
            + "".join(f"Print Assumptions {thm}.\n" for thm in corresp),
            directory,
        )
        v = directory / "Q25cbVerify.v"
        v.write_text(v_text, encoding="utf-8")
        rc = _compile_rocq(directory, v.name, timeout=60)
        solver_ledger.audit(rc.stdout, len(corresp), "Q25cb CBV erasure", ())


def _q25cb_package_scale_study() -> None:
    root = TOOLS.parent
    provider_src = (
        # REUSE-IgnoreStart
        b"// SPDX-License-Identifier: Apache-2.0\n"
        # REUSE-IgnoreEnd
        b"module Q25cbProvider;\n"
        b"public definition Vec<Nat, (n + n)> PreservePair(\n"
        b"    Nat n @ NatExact(0, 4),\n"
        b"    Nat dead_a @ NatExact(0, 0),\n"
        b"    Nat dead_b @ NatExact(0, 0),\n"
        b"    Vec<Nat, (n + n)> samples @ NatExact(1, 0)\n"
        b") => samples;\n"
        b"public definition Nat MixProvider(\n"
        b"    Nat x @ NatExact(1, 0),\n"
        b"    Nat unused @ NatExact(0, 0)\n"
        b") => x + 1;\n"
    )
    relay_src = (
        # REUSE-IgnoreStart
        b"// SPDX-License-Identifier: Apache-2.0\n"
        # REUSE-IgnoreEnd
        b"module Q25cbRelay;\n"
        b"import Q25cbProvider { PreservePair, MixProvider };\n"
        b"public definition Vec<Nat, (m + m)> RelayPair(\n"
        b"    Nat m @ NatExact(0, 4),\n"
        b"    Nat unused_r0 @ NatExact(0, 0),\n"
        b"    Nat unused_r1 @ NatExact(0, 0),\n"
        b"    Vec<Nat, (m + m)> xs @ NatExact(1, 0)\n"
        b") => PreservePair(m, 0, 0, xs);\n"
        b"public definition Nat RelayMix(\n"
        b"    Nat y @ NatExact(2, 0),\n"
        b"    Nat dead_r @ NatExact(0, 0)\n"
        b") => MixProvider(y, dead_r) + MixProvider(y, 0);\n"
    )
    client_src = (
        # REUSE-IgnoreStart
        b"// SPDX-License-Identifier: Apache-2.0\n"
        # REUSE-IgnoreEnd
        b"module Q25cbClient;\n"
        b"import Q25cbRelay { RelayPair, RelayMix };\n"
        b"public definition Vec<Nat, (k + k)> RouteClient(\n"
        b"    Nat k @ NatExact(0, 4),\n"
        b"    Nat dead_c0 @ NatExact(0, 0),\n"
        b"    Nat dead_c1 @ NatExact(0, 0),\n"
        b"    Vec<Nat, (k + k)> buf @ NatExact(1, 0)\n"
        b") => RelayPair(k, dead_c0, dead_c1, buf);\n"
        b"public definition Nat TotalClient(\n"
        b"    Nat z @ NatExact(4, 0),\n"
        b"    Nat drop_a @ NatExact(0, 0),\n"
        b"    Nat drop_b @ NatExact(0, 0)\n"
        b") => RelayMix(z, drop_a) + RelayMix(z, drop_b);\n"
    )

    with hf_parser.cached_build(root) as compiled:
        pkg_inputs = [
            (src, hf_parser.parse_source(compiled, src, surface=True))
            for src in (provider_src, relay_src, client_src)
        ]
        example_parsed = {
            name: (
                (root / "examples" / name).read_bytes(),
                hf_parser.parse_source(compiled, (root / "examples" / name).read_bytes(), surface=True),
            )
            for name in ("first_slice.hf", "word_count.hf")
        }

    scopes = {
        "Q25cbProvider": elaborate_types.PackageScope("inst_provider", frozenset({"Q25cbProvider"}), "math-2"),
        "Q25cbRelay": elaborate_types.PackageScope(
            "inst_relay", frozenset({"Q25cbProvider", "Q25cbRelay"}), "math-2"
        ),
        "Q25cbClient": elaborate_types.PackageScope(
            "inst_client", frozenset({"Q25cbProvider", "Q25cbRelay", "Q25cbClient"}), "math-2"
        ),
    }

    telemetry_skip: dict[str, tuple[int, int]] = {}
    res_skip = hf_elaborate.elaborate_package(
        pkg_inputs, scopes=scopes, enable_zero_type_use_skip=True, telemetry=telemetry_skip,
    )

    telemetry_noskip: dict[str, tuple[int, int]] = {}
    res_noskip = hf_elaborate.elaborate_package(
        pkg_inputs, scopes=scopes, enable_zero_type_use_skip=False, telemetry=telemetry_noskip,
    )

    for mod_name in ("Q25cbProvider", "Q25cbRelay", "Q25cbClient"):
        ensure(
            res_skip[mod_name].gallina == res_noskip[mod_name].gallina,
            f"Q25cb package skip altered Gallina for {mod_name}",
        )
    total_calls_skip = sum(c for c, _ in telemetry_skip.values())
    total_skips = sum(s for _, s in telemetry_skip.values())
    total_calls_noskip = sum(c for c, _ in telemetry_noskip.values())
    ensure(total_skips > 0, f"expected package-wide substitute_skips > 0, got {telemetry_skip}")
    ensure(
        telemetry_skip["Q25cbClient"][1] > 0,
        f"expected cross-module skips in Q25cbClient, got {telemetry_skip}",
    )
    ensure(
        total_calls_skip < total_calls_noskip,
        f"expected fewer total substitute() calls ({total_calls_skip} vs {total_calls_noskip})",
    )

    # Non-graded real systems examples must also produce identical Gallina with fewer substitute() calls.
    for ex_name, (src, parsed) in example_parsed.items():
        ex_skip, el_skip = hf_elaborate._checked_elaboration(src, parsed, enable_zero_type_use_skip=True)
        ex_noskip, el_noskip = hf_elaborate._checked_elaboration(src, parsed, enable_zero_type_use_skip=False)
        ensure(ex_skip.gallina == ex_noskip.gallina, f"Q25cb skip altered Gallina on {ex_name}")
        ensure(
            el_skip.substitute_calls * 2 < el_noskip.substitute_calls and el_skip.substitute_skips > 0,
            f"expected >50% substitute reduction on {ex_name}: {el_skip.substitute_calls} vs {el_noskip.substitute_calls}",
        )

    # Replay combined 3-module package in Rocq and audit via rocqchk.
    compiler = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory(prefix="holdfast-q25cb-pkg-") as temporary:
        directory = Path(temporary)
        units = [
            (f"{mname.lower()}.v", res_skip[mname].gallina.encode("utf-8"))
            for mname in ("Q25cbProvider", "Q25cbRelay", "Q25cbClient")
        ]
        rocq_cache.materialize_units(directory, units, compiler=compiler)
        corresp = [
            line.split()[1]
            for line in res_skip["Q25cbClient"].gallina.splitlines()
            if line.startswith("Theorem ") and "_erased_" in line and "_correspondence" in line
        ]
        ensure(len(corresp) >= 2, f"expected erased correspondence theorems in Q25cbClient, got {corresp}")
        client_mod = next(
            line.split()[1].rstrip(".")
            for line in res_skip["Q25cbClient"].gallina.splitlines()
            if line.startswith("Module HoldFastPackage_")
        )
        audit_file = directory / "Q25cbPkgAudit.v"
        audit_file.write_text(
            f"Require Import q25cbclient.\nImport {client_mod}.\n"
            + "".join(f"Print Assumptions {thm}.\n" for thm in corresp),
            encoding="utf-8",
        )
        rc = _compile_rocq(directory, audit_file.name, compiler=compiler, timeout=60)
        solver_ledger.audit(rc.stdout, len(corresp), "Q25cb package CBV erasure", ())
        axioms = rocq_cache.check_kernel(directory, ["q25cbprovider", "q25cbrelay", "q25cbclient"])
        ensure(not axioms, f"rocqchk reported unexpected axioms: {axioms}")


def _persistent_replay_session_and_recovery() -> None:
    root = TOOLS.parent
    valid_src = _MULTI_BINDER.read_bytes()
    bad_src = valid_src.replace(b"Nat a0 @ NatExact(1, 0)", b"Nat a0 @ NatExact(0, 0)")
    with hf_parser.cached_build(root) as compiled:
        valid_parsed = hf_parser.parse_source(compiled, valid_src, surface=True)
        bad_parsed = hf_parser.parse_source(compiled, bad_src, surface=True)

    persistent_res, _ = hf_elaborate._checked_elaboration(valid_src, valid_parsed)
    with patch.object(graded_source, "_rocq_top_command", return_value=None):
        single_res, _ = hf_elaborate._checked_elaboration(valid_src, valid_parsed)
    ensure(
        persistent_res.gallina == single_res.gallina,
        "persistent rocq top session altered graded Gallina receipts compared to single-session replay",
    )

    with contextlib.ExitStack() as stack:
        shared = graded_source.SharedReplayContext(stack)
        first_res, _ = hf_elaborate._checked_elaboration(valid_src, valid_parsed, graded_context=shared)
        ensure(shared.session is not None and shared.session.is_alive, "expected live shared rocq top session")
        failed = False
        try:
            hf_elaborate._checked_elaboration(bad_src, bad_parsed, graded_context=shared)
        except hf_elaborate.HoldFastError as error:
            failed = error.kind == "grade"
        ensure(failed, "expected grade failure on invalid allowance in shared session")
        recovered_res, _ = hf_elaborate._checked_elaboration(valid_src, valid_parsed, graded_context=shared)
        ensure(
            recovered_res.gallina == first_res.gallina,
            "shared rocq top session did not recover cleanly after rejected declaration",
        )


    source = TOOLS / "tests" / "fixtures" / "graded-dependent.hf"
    standalone = graded_source.check(root, source, "Quadruple")
    with patch.object(graded_source._PersistentRocqSession, "replay", side_effect=RuntimeError("worker exited")):
        fallback = graded_source.check(root, source, "Quadruple")
    ensure(fallback == standalone, "standalone batch fallback changed the checked demand or certificate")
    ensure(graded_source.check(root, source, "Quadruple") == standalone,
           "standalone Rocq replay did not renew its worker after a batch fallback")

    deadline = graded_source.REPLAY_DEADLINE.set(0.0)
    try:
        with (patch.object(graded_source, "_replay", side_effect=AssertionError("a timeout cannot fall back")),
              raises(subprocess.TimeoutExpired)):
            graded_source.check(root, source, "Quadruple")
    finally:
        graded_source.REPLAY_DEADLINE.reset(deadline)
    ensure(graded_source.check(root, source, "Quadruple") == standalone,
           "standalone Rocq replay did not recover after a timeout")


def _concurrent_graded_replay() -> None:
    with tempfile.TemporaryDirectory() as temporary, contextlib.ExitStack() as stack:
        directory = Path(temporary)
        hashes = {"support.v": "unchanged"}
        key = "same-certificate"
        lowerer = Mock()
        owner_started, waiter_missed, release = threading.Event(), threading.Event(), threading.Event()
        read = graded_replay._read_replay_cache

        def observe_read(entry: Path, name: str) -> tuple[list[list[object]], str] | None:
            hit = read(entry, name)
            if owner_started.is_set() and hit is None:
                waiter_missed.set()
            return hit

        def produce(*_args: object) -> tuple[dict[str, str], list[list[object]], str]:
            owner_started.set()
            ensure(release.wait(10), "graded proof worker timed out waiting for its test caller")
            return hashes, [[1]], "checked"

        stack.enter_context(patch.object(graded_replay, "_replay_cache_allowed", return_value=True))
        stack.enter_context(patch.object(graded_replay, "_support_hashes", return_value=hashes))
        stack.enter_context(patch.object(graded_replay, "_replay_cache_key", return_value=(directory, key)))
        stack.enter_context(patch.object(graded_replay, "_read_replay_cache", side_effect=observe_read))
        live = stack.enter_context(patch.object(graded_replay.SharedReplayContext, "_replay_live", side_effect=produce))

        def replay(*, cold: bool = False, default_context: bool = False) -> tuple[dict[str, str], list[list[object]], str]:
            if default_context:
                return graded_replay._replay_check(directory, ["rocq", "c"], lowerer, key)
            with contextlib.ExitStack() as session:
                context = graded_replay.SharedReplayContext(session, compiler=["rocq", "c"], use_cache=True)
                return context.replay(directory, lowerer, key, batch_only=cold)

        with ThreadPoolExecutor(max_workers=2) as workers:
            first = workers.submit(replay, default_context=True)
            try:
                ensure(owner_started.wait(10), "graded proof owner did not start")
                second = workers.submit(replay)
                ensure(waiter_missed.wait(10), "second worker did not observe the cold key")
                for default_context in (False, True):
                    token = graded_replay.REPLAY_DEADLINE.set(time.monotonic() + 0.1)
                    try:
                        with raises(subprocess.TimeoutExpired):
                            replay(default_context=default_context)
                    finally:
                        graded_replay.REPLAY_DEADLINE.reset(token)
                ensure(read(directory / key, key) is None, "unfinished proof published a receipt")
            finally:
                release.set()
            ensure(first.result() == second.result() == replay(), "concurrent replay returned different evidence")
        ensure(live.call_count == 1, "concurrent graded replay computed the same proof more than once")
        replay(cold=True)
        ensure(live.call_count == 2, "batch-only qualification consumed a warm receipt")

        key = "failed-certificate"
        stack.enter_context(patch.object(graded_replay, "_replay_cache_key", return_value=(directory, key)))
        live.side_effect = RuntimeError("rejected proof")
        with raises(RuntimeError):
            replay()
        ensure(read(directory / key, key) is None, "failed graded proof left a success receipt")
        live.side_effect = produce
        ensure(replay() == (hashes, [[1]], "checked"), "a failed proof worker prevented retry")


def _batch_checker_controls() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-rocq-batch-ctrl-") as temporary:
        base = Path(temporary)
        batch = rocq_cache.BatchChecker(prefix="holdfast-batch-unit-")
        ensure(batch.unique_stem("Sample") == "Sample"
               and batch.unique_stem("Sample") == "Sample_2",
               "BatchChecker did not disambiguate duplicate stems")
        batch.register("unit_a")
        batch.register("unit_b")
        batch.register("unit_a")
        ensure(batch.units == ("unit_a", "unit_b"), "BatchChecker did not deduplicate registered units")
        work_dir = batch.work_dir
        ensure(work_dir.is_dir(), "BatchChecker did not create work_dir on access")
        (work_dir / "unit_a.vo").write_bytes(b"vo_a")
        (work_dir / "unit_a.v").write_bytes(b"Definition a := 0.\n")
        fake_chk = base / "fake-rocqchk"
        fake_chk.write_text("#!/bin/sh\n", encoding="utf-8")
        seen_cmds: list[list[str]] = []
        clean_summary = (
            "\nCONTEXT SUMMARY\n===============\n\n"
            "* Theory: Set is predicative\n"
            "* Theory: Rewrite rules are not allowed\n"
            "* Axioms: <none>\n"
            "* Constants/Inductives relying on type-in-type: <none>\n"
            "* Constants/Inductives relying on unsafe (co)fixpoints: <none>\n"
            "* Inductives whose positivity is assumed: <none>\n"
        )

        def fake_run(cmd: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
            seen_cmds.append(cmd)
            run_cwd = Path(str(kwargs["cwd"]))
            ensure(run_cwd != work_dir, "rocqchk ran in mutable build work_dir instead of isolated staging")
            ensure((run_cwd / "unit_a.vo").is_file() and not (run_cwd / "unit_a.v").exists(),
                   "isolated rocqchk stage did not copy only .vo artifacts")
            env_map = kwargs.get("env")
            ensure(isinstance(env_map, dict) and "COQPATH" not in env_map and "ROCQPATH" not in env_map,
                   "rocqchk environment did not scrub ambient prover search paths")
            return subprocess.CompletedProcess(cmd, 0, "", clean_summary)

        with (patch.dict("os.environ", {"VOS_ROCQCHK": str(fake_chk), "COQPATH": "/amb", "ROCQPATH": "/amb"}),
              patch.object(rocq_cache.subprocess, "run", side_effect=fake_run)):
            ensure(proofenv.rocqchk_command() == [str(fake_chk)], "VOS_ROCQCHK override was ignored")
            batch.verify_all()
        ensure(seen_cmds == [[str(fake_chk), "-silent", "-o", "unit_a", "unit_b"]],
               f"BatchChecker ran unexpected rocqchk command: {seen_cmds!r}")
        ensure(not work_dir.exists(), "BatchChecker did not clean up its temporary directory")


def _cached_prelude_controls() -> None:
    prelude = rocq_cache.prelude_source().decode("utf-8")
    ensure("From Corelib Require Import Init.Datatypes Init.Nat Init.Logic Init.Specif Init.Peano." in prelude
           and "Lia" not in prelude and "ZArith" not in prelude
           and "ZArith.BinInt" in elaborate_types._EXTENT_PRELUDE
           and "Lia" in elaborate_types._EXTENT_PRELUDE,
           "prelude_source altered _PRELUDE directives unexpectedly")
    with tempfile.TemporaryDirectory(prefix="holdfast-prelude-ctrl-") as temporary:
        base = Path(temporary)
        out = base / "work"
        out.mkdir()
        plain = "Module Plain.\nDefinition x := 1.\nEnd Plain.\n"
        unchanged, used_plain = rocq_cache.use_cached_prelude(plain, out)
        ensure(not used_plain and unchanged == plain, "use_cached_prelude altered output without _PRELUDE")
        sample = ("(* header *)\nModule Sample.\n\n"
                  + rocq_cache.elaborate_types._PRELUDE
                  + "\nDefinition x := 1.\nEnd Sample.\n")
        fake_calls: list[str] = []

        def fake_materialize(directory: Path, **_kwargs: object) -> None:
            fake_calls.append(str(directory))
            (directory / "HoldFastPrelude.vo").write_bytes(b"vo")

        with patch.object(rocq_cache, "materialize_prelude", side_effect=fake_materialize):
            rewritten, used = rocq_cache.use_cached_prelude(sample, out)
        ensure(used and len(fake_calls) == 1 and (out / "HoldFastPrelude.vo").is_file(),
               "use_cached_prelude did not materialize HoldFastPrelude.vo")
        expected_prefix = (
            "(* header *)\n"
            "Require Import HoldFastPrelude.\n"
            + rocq_cache._PRELUDE_REQUIRES
            + "Module Sample.\n\n"
            + rocq_cache._PRELUDE_IMPORTS
        )
        ensure(rewritten.startswith(expected_prefix)
               and "Definition x := 1." in rewritten
               and rocq_cache.elaborate_types._PRELUDE not in rewritten,
               "use_cached_prelude produced unexpected rewritten source")


def _replay_graded_support_units() -> None:
    batch = rocq_cache.BatchChecker()
    _replay("graded_pure", "GradedPure", _PURE_PROOFS, batch=batch)
    _replay("graded_domains", "GradedDomains", _DOMAIN_PROOFS, ("graded_pure",), batch=batch)
    _replay("graded_domain_exprs", "GradedDomainExprs", _DOMAIN_EXPR_PROOFS,
            ("graded_pure", "graded_domains"), batch=batch)
    batch.verify_all()


def _rocqchk_and_compile_cache_controls() -> None:
    clean_summary = (
        "\nCONTEXT SUMMARY\n===============\n\n"
        "* Theory: Set is predicative\n"
        "* Theory: Rewrite rules are not allowed\n"
        "* Axioms: <none>\n"
        "* Constants/Inductives relying on type-in-type: <none>\n"
        "* Constants/Inductives relying on unsafe (co)fixpoints: <none>\n"
        "* Inductives whose positivity is assumed: <none>\n"
    )
    with tempfile.TemporaryDirectory(prefix="holdfast-chk-compile-cache-") as temporary:
        base = Path(temporary)
        chk_cache = base / "chk-cache"
        compile_cache = base / "compile-cache"
        work = base / "work"
        work.mkdir()
        (work / "Unit.vo").write_bytes(b"vo-v1")
        fake_chk = base / "fake-rocqchk"
        fake_chk.write_text("#!/bin/sh\n", encoding="utf-8")
        fake_rocq = base / "fake-rocq"
        fake_rocq.write_text("#!/bin/sh\n", encoding="utf-8")

        chk_calls = 0

        def fake_chk_run(cmd: list[str], **_kwargs: object) -> subprocess.CompletedProcess[str]:
            nonlocal chk_calls
            chk_calls += 1
            return subprocess.CompletedProcess(cmd, 0, "", clean_summary)

        with (
            patch.dict("os.environ", {"VOS_ROCQCHK": str(fake_chk), "VOS_ROCQ": str(fake_rocq)}),
            patch.object(rocq_cache.subprocess, "run", side_effect=fake_chk_run),
        ):
            ensure(rocq_cache.check_kernel(work, ["Unit"], cache_dir=chk_cache) == [], "initial check failed")
            ensure(chk_calls == 1, f"expected 1 rocqchk call on miss, got {chk_calls}")
            ensure(rocq_cache.check_kernel(work, ["Unit"], cache_dir=chk_cache) == [], "cache hit failed")
            ensure(chk_calls == 1, f"rocqchk cache hit re-invoked rocqchk ({chk_calls})")

            (work / "Unit.vo").write_bytes(b"vo-v2")
            ensure(rocq_cache.check_kernel(work, ["Unit"], cache_dir=chk_cache) == [], "tamper re-run failed")
            ensure(chk_calls == 2, f"1-byte .vo edit did not invalidate rocqchk cache ({chk_calls})")

            with raises(ValueError, msg="allowed_axioms mismatch must still raise ValueError"):
                rocq_cache.check_kernel(work, ["Unit"], allowed_axioms=("Ax.missing",), cache_dir=chk_cache)

            ensure(
                rocq_cache.check_kernel(work, ["Unit"], use_cache=False, cache_dir=chk_cache) == [],
                "use_cache=False check failed",
            )
            ensure(chk_calls >= 3, "use_cache=False did not force a fresh rocqchk run")

            scoped_dir = base / "scoped"
            scoped_dir.mkdir()
            (scoped_dir / "RootDep.v").write_bytes(b"Definition d := 1.\n")
            (scoped_dir / "RootDep.vo").write_bytes(b"dep-v1")
            (scoped_dir / "LeafUnit.v").write_bytes(b"Require Import RootDep.\nDefinition u := d.\n")
            (scoped_dir / "LeafUnit.vo").write_bytes(b"leaf-v1")
            (scoped_dir / "Unrelated.vo").write_bytes(b"unrelated-v1")
            calls_before_scoped = chk_calls
            ensure(rocq_cache.check_kernel(scoped_dir, ["LeafUnit"], cache_dir=chk_cache) == [],
                   "scoped initial check failed")
            ensure(chk_calls == calls_before_scoped + 1, "scoped initial check did not invoke rocqchk")
            (scoped_dir / "Unrelated.vo").write_bytes(b"unrelated-v2")
            ensure(rocq_cache.check_kernel(scoped_dir, ["LeafUnit"], cache_dir=chk_cache) == [],
                   "scoped check failed after unrelated edit")
            ensure(chk_calls == calls_before_scoped + 1,
                   "unrelated .vo edit invalidated scoped rocqchk cache")
            (scoped_dir / "RootDep.vo").write_bytes(b"dep-v2")
            ensure(rocq_cache.check_kernel(scoped_dir, ["LeafUnit"], cache_dir=chk_cache) == [],
                   "scoped check failed after dependency edit")
            ensure(chk_calls == calls_before_scoped + 2,
                   "transitive dependency .vo edit did not invalidate scoped rocqchk cache")

        compile_calls: list[str] = []

        def fake_compile_run(cmd: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
            cwd = Path(str(kwargs["cwd"]))
            unit_name = cmd[-1]
            compile_calls.append(unit_name)
            text = (cwd / unit_name).read_text(encoding="utf-8")
            if "FAIL" in text:
                return subprocess.CompletedProcess(cmd, 1, "", "Error: deliberate failure")
            dep = (cwd / "Dep.vo").read_bytes() if (cwd / "Dep.vo").is_file() else b""
            (cwd / f"{Path(unit_name).stem}.vo").write_bytes(b"compiled:" + text.encode("utf-8") + dep)
            (cwd / "Assumptions.out").write_text("Closed under the global context\n", encoding="utf-8")
            return subprocess.CompletedProcess(cmd, 0, "ok-stdout\n", "")

        (work / "Dep.v").write_bytes(b"Definition dep := 0.\n")
        (work / "Dep.vo").write_bytes(b"dep-v1")
        with patch.object(rocq_cache.subprocess, "run", side_effect=fake_compile_run):
            res1 = rocq_cache.compile_cached_unit(
                work,
                "Leaf.v",
                b"Require Import Dep.\nDefinition leaf := dep.\n",
                compiler=[str(fake_rocq), "c", "-q"],
                redirect_outputs=("Assumptions.out",),
                cache_dir=compile_cache,
            )
            ensure(
                res1.returncode == 0
                and res1.stdout == "ok-stdout\n"
                and (work / "Assumptions.out").read_text(encoding="utf-8") == "Closed under the global context\n"
                and compile_calls == ["Leaf.v"],
                f"cold cached compile failed: {res1!r}, calls={compile_calls!r}",
            )

            work2 = base / "work2"
            work2.mkdir()
            (work2 / "Dep.v").write_bytes(b"Definition dep := 0.\n")
            (work2 / "Dep.vo").write_bytes(b"dep-v1")
            res2 = rocq_cache.compile_cached_unit(
                work2,
                "Leaf.v",
                b"Require Import Dep.\nDefinition leaf := dep.\n",
                compiler=[str(fake_rocq), "c", "-q"],
                redirect_outputs=("Assumptions.out",),
                cache_dir=compile_cache,
            )
            ensure(
                res2.returncode == 0
                and res2.stdout == "ok-stdout\n"
                and (work2 / "Leaf.vo").read_bytes() == (work / "Leaf.vo").read_bytes()
                and (work2 / "Assumptions.out").read_text(encoding="utf-8") == "Closed under the global context\n"
                and compile_calls == ["Leaf.v"],
                f"warm compile cache re-ran rocq c or lost outputs: calls={compile_calls!r}",
            )

            (work2 / "Dep.vo").write_bytes(b"dep-v2")
            res3 = rocq_cache.compile_cached_unit(
                work2,
                "Leaf.v",
                b"Require Import Dep.\nDefinition leaf := dep.\n",
                compiler=[str(fake_rocq), "c", "-q"],
                redirect_outputs=("Assumptions.out",),
                cache_dir=compile_cache,
            )
            ensure(res3.returncode == 0 and compile_calls == ["Leaf.v", "Leaf.v"],
                   f"dep change did not invalidate compile cache: {compile_calls!r}")

            bad1 = rocq_cache.compile_cached_unit(
                work2,
                "Bad.v",
                b"FAIL\n",
                compiler=[str(fake_rocq), "c", "-q"],
                cache_dir=compile_cache,
            )
            bad2 = rocq_cache.compile_cached_unit(
                work2,
                "Bad.v",
                b"FAIL\n",
                compiler=[str(fake_rocq), "c", "-q"],
                cache_dir=compile_cache,
            )
            ensure(bad1.returncode == 1 and bad2.returncode == 1
                   and compile_calls == ["Leaf.v", "Leaf.v", "Bad.v", "Bad.v"],
                   f"failed compile was cached: {compile_calls!r}")


def _replay_imports() -> None:
    source = (
        '(* Require Import Hidden. *) Definition msg := "Require Import Hidden.".\n'
        "Require Export Parent. Require Import Parent.\n"
    )
    ensure(solver_ledger.unit_imports(source) == ("Parent",), "incorrect imports in comments or strings")
    with tempfile.TemporaryDirectory(prefix="holdfast-replay-imports-") as tmp:
        work = Path(tmp)
        (work / "Leaf.v").write_text(source, encoding="utf-8")
        for name in ("Leaf", "First", "Other", "Hidden"):
            (work / f"{name}.vo").write_bytes(name.encode())
            if name != "Leaf":
                (work / f"{name}.v").write_bytes(b"")
        parent = work / "Parent.v"
        parent.write_bytes(b"Require Import First.")

        def dependencies(expected: set[str]) -> None:
            kernel = rocq_cache._kernel_dependency_vos(work, ["Leaf"])
            ensure(kernel is not None and {rel for rel, _ in kernel} == {"Leaf.vo", *expected},
                   "kernel replay used stale imports")
            compiled = rocq_cache._compile_dependency_digests(work, "Leaf.v", source.encode())
            ensure({rel for rel, _ in compiled} == expected, "compilation used stale imports")

        dependencies(set())
        (work / "Parent.vo").write_bytes(b"parent")
        dependencies({"Parent.vo", "First.vo"})
        parent.write_bytes(b"Require Import Other.")
        dependencies({"Parent.vo", "Other.vo"})
        parent.unlink()
        ensure(rocq_cache._kernel_dependency_vos(work, ["Leaf"]) is None, "opaque import was narrowed")
        all_deps = rocq_cache._compile_dependency_digests(work, "Leaf.v", source.encode())
        ensure({rel for rel, _ in all_deps} == {"Parent.vo", "First.vo", "Other.vo", "Hidden.vo"},
               "opaque import did not bind all compiled dependencies")


def _lazy_replay_context_without_prover() -> None:
    with (
        patch.object(proofenv, "rocq_command", side_effect=SystemExit("no prover")) as mock_rocq,
        contextlib.ExitStack() as stack,
    ):
        replay = graded_source.ModuleReplay(
            TOOLS.parent,
            _SurfaceSyntaxDecoder(b"module M;\n"),
            {"declarations": []},
            stack,
        )
        verdict = replay.check({"kind": "domain", "name": {"name": "D"}}, lambda _n: None)
        ensure(verdict == (set(), None), f"unexpected domain verdict: {verdict!r}")
        ensure(mock_rocq.call_count == 0, f"expected no prover lookup without graded replay, got {mock_rocq.call_count}")


def cases() -> list[Case]:
    return [Case("support cache reuses verified .vo artifacts and repairs corruption", _support_cache_controls),
            Case("concurrent graded proof replay shares successful work and respects caller deadlines", _concurrent_graded_replay),
            Case("rocqchk batch checker deduplicates units and cleans up", _batch_checker_controls),
            Case("rocqchk and compile caches invalidate on .vo edits and skip failures", _rocqchk_and_compile_cache_controls),
            Case("Rocq replay re-resolves imports and follows edited transitive sources", _replay_imports),
            Case("cached HoldFastPrelude rewrites elaborate output cleanly", _cached_prelude_controls),
            Case("ModuleReplay defers prover lookup until graded replay", _lazy_replay_context_without_prover),
            Case("grade diagnostics distinguish branch rows and bound expression display", _branch_diagnostics),
            Case("grade diagnostics locate unequal branches in vector indices", _index_branch_demand,
                 lane="toolchain"),
            Case("pure dependent usage, ordered grade domains, and kernel check",
                 _replay_graded_support_units, lane="toolchain"),
            Case("source-bound exact grades and dependent partial application replay", _source_replay, lane="toolchain"),
            Case("source-bound natural bounds and exact type dependencies", _bounded_source_replay, lane="toolchain"),
            Case("graded type-valued identity and universe specialization replay", _type_identity_source_replay,
                 lane="toolchain"),
            Case("graded value application preserves dependent and callable argument types", _value_application,
                 lane="toolchain"),
            Case("graded let sequences the initializer and substitutes independent type demand", _graded_let,
                 lane="toolchain"),
            Case("graded locals keep Box and dependent callback types", _graded_let_modal, lane="toolchain"),
            Case("default elaboration checks source grades before Gallina emission", _default_source_replay, lane="toolchain"),
            Case("explicit (s, r) type grades and Presence domain source replay", _type_grades_and_presence_replay,
                 lane="toolchain"),
            Case("symbolic natural bounds check both branches before emission", _symbolic_bound_branches,
                 lane="toolchain"),
            Case("symbolic branch expansion stops at a located proof budget", _symbolic_bound_comparison_budget,
                 lane="toolchain"),
            Case("symbolic exact branch demands prove universal equality", _symbolic_exact_branches, lane="toolchain"),
            Case("symbolic allowances check nested let and lambda binders", _nested_symbolic_binders, lane="toolchain"),
            Case("symbolic box payloads check computation and type demand", _symbolic_box_payload, lane="toolchain"),
            Case("symbolic product and record payloads check computation demand", _symbolic_pair_and_record_payloads,
                 lane="toolchain"),
            Case("generic records substitute concrete and symbolic grade arguments into field allowances",
                 _generic_record_grade_substitution, lane="toolchain"),
            Case("custom domain, inductive families, grade polymorphism, local inference, and CLI replay",
                 _domains_and_grade_polymorphism, lane="toolchain"),
            Case("zero-type-use substitution skipping preserves multi-binder elaboration",
                 _zero_type_use_skip_agreement, lane="toolchain"),
            Case("Q25cb package-scale cross-module skipping study and Rocq replay",
                 _q25cb_package_scale_study, lane="toolchain"),
            Case("persistent rocq top session matches single-session receipts and recovers on errors",
                 _persistent_replay_session_and_recovery, lane="toolchain")]
