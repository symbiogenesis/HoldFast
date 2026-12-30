# SPDX-License-Identifier: Apache-2.0
"""Tests for Q25be graded lowering and erasure onto concrete runtime representations."""

from __future__ import annotations

import tempfile
from pathlib import Path
from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import (
    HoldFastError,
    elaborate,
    graded_exchange,
    graded_lowering_erasure,
    graded_source,
    parser,
    rocq_cache,
    solver_ledger,
    sync_lowering,
)
from toolchain.elaborate_types import _PRELUDE

INDEPENDENT_CASES = True
ROOT = TOOLS.parent


def _rocq_proofs_case() -> None:
    rocq_text = graded_lowering_erasure.GRADED_LOWERING_ERASURE_V.read_text(encoding="utf-8")
    ensure(not solver_ledger.ledger(rocq_text), "graded_lowering_erasure.v must declare zero axioms")
    ensure(
        len(graded_lowering_erasure.GRADED_LOWERING_ERASURE_THEOREMS) >= 10,
        "expected at least 10 theorems in GradedLoweringErasure",
    )

    units = [
        ("graded_cbv_span_carrier.v", _PRELUDE.encode("utf-8")),
        *(
            (f"{dep}.v", (graded_lowering_erasure.ROCQ_DIR / f"{dep}.v").read_bytes())
            for dep in graded_lowering_erasure.ROCQ_DEPENDENCIES
        ),
        ("graded_lowering_erasure.v", rocq_text.encode("utf-8")),
    ]
    axioms, _, _ = rocq_cache.verify_gallina_units(
        units,
        audit_imports=("graded_lowering_erasure",),
        theorem_refs=[
            f"GradedLoweringErasure.{name}"
            for name in graded_lowering_erasure.GRADED_LOWERING_ERASURE_THEOREMS
        ],
        module_name="GradedLoweringErasure",
        audit_filename="AuditGradedLoweringErasureTest.v",
        prefix="holdfast-gle-test-rocq-",
    )
    ensure(axioms == [], f"expected 0 axioms under rocqchk, got {axioms!r}")


def _qualify_end_to_end_case() -> None:
    report = graded_lowering_erasure.qualify_graded_lowering_erasure(ROOT, replay_rocq=True)
    ensure(report.get("schema") == 1, f"unexpected schema: {report.get('schema')!r}")
    ensure(report.get("item") == "Q25be", f"unexpected item: {report.get('item')!r}")
    ensure(report.get("accepted") is True, f"expected accepted=True: {report!r}")
    ensure(report.get("rocq_verified") is True, "expected rocq_verified=True")
    ensure(report.get("axioms") == [], f"unexpected axioms: {report.get('axioms')!r}")
    theorems = cast("list[str]", report.get("theorems"))
    ensure(len(theorems) >= 10, f"expected >= 10 theorems, got {len(theorems)}")
    exchange = cast("dict[str, object]", report["exchange"])
    ensure(exchange["rocq_verified"] is True and exchange["cases"] == 131072, "missing exchange replay")
    ensure(exchange["theorems"] == [
        "retained_arguments", "erase_sequence", "ordered_trace", "emitted_writes",
        "last_write", "erased_result", "zero_use_and_reuse",
    ], "missing exchange obligation")
    subjects = cast("list[str]", exchange["source_obligations"])
    ensure(len(subjects) == len(set(subjects)) == 70, "incomplete graded source replay")
    representation = cast("dict[str, object]", exchange["representation"])
    ensure(representation["rocq_verified"] is True and representation["theorems"] == [
        "exact_callback", "bounded_callback", "promote", "project_erases",
        "store_preserves", "represented_sequence", "caller_reuse",
        "valid_transfer", "inhabited_entry", "refused_entries", "body_demand", "checked_application",
    ], "missing represented client theorem")
    for key in ("exact_fixture", "bounded_fixture"):
        client = cast("dict[str, object]", report[key])
        declarations = cast("dict[str, object]", client["declarations"])
        for declaration in declarations:
            ensure(f"Demand{declaration}.source_closed_sound" in subjects
                   and f"HoldFast_{client['module']}.holdfast_erased_{declaration}_correspondence" in subjects,
                   f"missing typed or erased replay of {declaration}")
    for key in ("execution", "trace_execution"):
        run = cast("dict[str, object]", exchange[key])
        passes = cast("dict[str, dict[str, object]]", run["optimizations"])
        ensure(passes["-O0"]["returncode"] == passes["-O2"]["returncode"] == 0, "exchange execution failed")

    pending = report.get("pending_external_producers")
    ensure(
        isinstance(pending, dict) and {"Q25am", "Q25an", "Q25ao", "Q25aq"} <= set(pending),
        f"missing pending_external_producers: {pending!r}",
    )

    neg = report.get("negative_controls")
    ensure(isinstance(neg, list) and len(neg) == 6, f"expected 6 negative controls, got {neg!r}")
    leak = next(row for row in cast("list[dict[str, object]]", neg) if row["name"] == "fault_injected_witness_leak")
    ensure("leaked_witness" in str(leak["caught_layout_error"])
           and "leaked into runtime observations" in str(leak["caught_observation_error"]),
           f"faulty C variants did not fail for the expected reason: {leak}")
    motive = next(row for row in cast("list[dict[str, object]]", neg) if row["name"] == "wrong_indexed_motive")
    ensure(motive["kind"] == "grade" and motive["line"] == 28 and motive["column"] == 1
           and "ErrMotiveMismatch" in str(motive["message"]), f"wrong refusal for altered motive: {motive}")

    exec_rep = cast("dict[str, object]", report["execution"])
    opts = cast("dict[str, dict[str, object]]", exec_rep["optimizations"])
    ensure("-O0" in opts and "-O2" in opts, f"expected -O0 and -O2 execution results: {opts!r}")
    ensure(
        opts["-O0"]["stdout_sha256"] == opts["-O2"]["stdout_sha256"],
        "C11 output differed between -O0 and -O2",
    )

    compcert = cast("dict[str, object]", exec_rep["compcert_sail"])
    if graded_lowering_erasure.FREEHOLD_CCOMP_PATH.is_file():
        ensure(compcert.get("available") is True, f"expected CompCert available: {compcert!r}")
        ensure(compcert.get("exit_code") == 0, f"CompCert compilation failed: {compcert!r}")
    else:
        ensure(isinstance(compcert.get("available"), bool), f"invalid compcert_sail report: {compcert!r}")


def _exact_and_bounded_erasure_case() -> None:
    report = graded_lowering_erasure.qualify_graded_lowering_erasure(ROOT, replay_rocq=False)
    exchange = cast("dict[str, object]", report["exchange"])
    model = cast("dict[str, object]", exchange["representation"])
    ensure(model["rocq_verified"] is False, "skipped representation proof reported as verified")
    exact = cast("dict[str, object]", report["exact_fixture"])
    bounded = cast("dict[str, object]", report["bounded_fixture"])

    exact_decls = cast("dict[str, dict[str, object]]", exact["declarations"])
    bounded_decls = cast("dict[str, dict[str, object]]", bounded["declarations"])
    for index in (exact_decls["TypeOnlyIndexField"], bounded_decls["BoundedTypeOnlyIndex"]):
        rows = cast("dict[str, object]", index["annotation_type_uses"])
        result_row = cast("list[dict[str, object]]", index["result_type_uses"])
        ensure(rows["samples"] == result_row and len(result_row) == 1
               and result_row[0]["name"] == "extent" and result_row[0]["uses"] == 2,
               "zero-computation index lost either its parameter row or its result row")

    ensure(
        exact_decls["ExactZeroBinder"]["binders"]
        == [{"name": "unused", "computation": 0, "type": 0}, {"name": "live", "computation": 2, "type": 0}],
        f"unexpected ExactZeroBinder demands: {exact_decls['ExactZeroBinder']!r}",
    )
    ensure(
        exact_decls["BuildAndEraseExtent"]["binders"]
        == [{"name": "n", "computation": 0, "type": 6}, {"name": "samples", "computation": 0, "type": 2}],
        f"unexpected BuildAndEraseExtent demands: {exact_decls['BuildAndEraseExtent']!r}",
    )
    ensure(
        bounded_decls["BoundedZeroBinder"]["binders"]
        == [{"name": "unused", "computation": 0, "type": 0}, {"name": "live", "computation": 2, "type": 0}],
        f"unexpected BoundedZeroBinder demands: {bounded_decls['BoundedZeroBinder']!r}",
    )
    ensure(
        bounded_decls["ReturnBoundedBox"]["binders"]
        == [{"name": "n", "computation": 3, "type": 0}],
        f"unexpected ReturnBoundedBox demands: {bounded_decls['ReturnBoundedBox']!r}",
    )
    ensure(
        len(cast("list[str]", exact["correspondence_theorems"])) >= 6
        and len(cast("list[str]", bounded["correspondence_theorems"])) >= 6,
        "expected CBV erasure correspondence theorems for both NatExact and NatBound fixtures",
    )


def _runtime_c11_erasure_case() -> None:
    with parser.cached_build(ROOT) as compiled:
        lowered_by_variant: list[sync_lowering.LoweredModule] = []
        for _, mapping in graded_lowering_erasure.WITNESS_VARIANTS:
            src = graded_lowering_erasure._instantiate_runtime_source(mapping)
            parsed = parser.parse_source(compiled, src, surface=True)
            checked = elaborate.elaborate(src, parsed)
            lowered_by_variant.append(sync_lowering.lower_module(src, parsed, checked=checked))

    left, right = lowered_by_variant
    ensure(left.c_source == right.c_source, "distinct erased witnesses produced different C11 source")
    projection = graded_lowering_erasure._verify_erasure_c_projection(left.c_source)
    ensure(
        projection["scoped_cell_fields"] == ["unsigned char Value;"],
        f"unexpected ScopedCell C layout: {projection!r}",
    )
    agreement = graded_lowering_erasure._check_observation_agreement(
        graded_lowering_erasure._observe_witness(left.c_source),
        graded_lowering_erasure._observe_witness(right.c_source),
    )
    ensure(
        agreement["stdout"] == graded_lowering_erasure._EXPECTED_STDOUT,
        f"unexpected runtime erasure stdout: {agreement['stdout']!r}",
    )


def _certificate_controls() -> None:
    src = graded_lowering_erasure.EXACT_ERASURE_SOURCE
    domain = graded_source.GradeDomain.EXACT
    decl = "BuildAndEraseExtent"
    with parser.cached_build(ROOT) as compiled, tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Client.hf"
        path.write_bytes(src)
        report = graded_source.check(ROOT, path, decl, domain=domain)
        checked = elaborate.elaborate(src, parser.parse_source(compiled, src, surface=True))
        bind = graded_exchange.bind_certificate
        cert, digest = bind(checked.gallina, checked.source_sha256, decl, domain, report)
        for change, detail in (
            ({"source_sha256": "0" * 64}, "stale graded source"),
            ({"declaration": "OpenZeroBox"}, "stale graded source"),
            ({"domain": "NatBound"}, "stale graded source"),
            ({"kernel_sha256": {}}, "differs from elaboration"),
            ({"gallina": cert.decode().replace("[2; 4]", "[2; 3]")}, "differs from elaboration"),
        ):
            with raises(ValueError) as refused:
                bind(checked.gallina, checked.source_sha256, decl, domain, {**report, **change})
            ensure(detail in str(refused.exception), str(refused.exception))
        for emission, detail in (
            (checked.gallina.replace(digest, "0" * 64), "differs from elaboration"),
            (checked.gallina.replace(f"erasure link for {decl}:", "erasure link for Other:"), "stale erasure link"),
        ):
            with raises(ValueError) as refused:
                bind(emission, checked.source_sha256, decl, domain, report)
            ensure(detail in str(refused.exception), str(refused.exception))


def _negative_controls_case() -> None:
    with parser.cached_build(ROOT) as compiled:
        for bad_name, bad_src, expected in (
            (
                "nat_exact_allowance_violation",
                graded_lowering_erasure.EXACT_ERASURE_SOURCE.replace(
                    b"Nat live @ NatExact(2, 0)", b"Nat live @ NatExact(3, 0)"
                ),
                "fails exact computation demand",
            ),
            (
                "nat_bound_allowance_violation",
                graded_lowering_erasure.BOUNDED_ERASURE_SOURCE.replace(
                    b"Nat live @ NatBound(3, 0)", b"Nat live @ NatBound(1, 0)"
                ),
                "fails bounded computation demand",
            ),
            (
                "unrelated_box_grade_return",
                graded_lowering_erasure.EXACT_ERASURE_SOURCE.replace(
                    b"ReturnExactBox(Nat n @ NatExact(2, 0)) => Box<Nat, 2>(n);",
                    b"ReturnExactBox(Nat n @ NatExact(2, 0)) => Box<Nat, 1>(n);",
                ),
                "fails exact computation demand",
            ),
            (
                "stale_type_use_demand_row",
                graded_lowering_erasure.EXACT_ERASURE_SOURCE.replace(
                    b"Vec<Nat, (extent + extent)> samples @ NatExact(1, 0)",
                    b"Vec<Nat, extent> samples @ NatExact(1, 0)",
                ),
                "fails exact type-use demand",
            ),
        ):
            parsed = parser.parse_source(compiled, bad_src, surface=True)
            with raises(HoldFastError, msg=f"{bad_name} passed elaboration unexpectedly") as failure:
                elaborate.elaborate(bad_src, parsed)
            ensure(expected in failure.exception.message, f"{bad_name}: {failure.exception}")

    with raises(ValueError, msg="missing explicit ccomp_path must be refused"):
        graded_lowering_erasure.qualify_graded_lowering_erasure(
            ROOT,
            ccomp_path=ROOT / "nonexistent-ccomp-binary",
            replay_rocq=False,
        )


def cases() -> list[Case]:
    return [
        Case("Bind reconstructed demand to the emitted graded client", _certificate_controls, lane="toolchain"),
        Case("Q25be Rocq graded lowering erasure proofs (0 axioms under rocqchk)", _rocq_proofs_case, lane="toolchain"),
        Case("Q25be qualify_graded_lowering_erasure end-to-end", _qualify_end_to_end_case, lane="toolchain"),
        Case("Q25be NatExact and NatBound graded fixture erasure and correspondence", _exact_and_bounded_erasure_case, lane="toolchain"),
        Case("Q25be runtime C11 CBV order, Span writeback, frame, and failure erasure", _runtime_c11_erasure_case, lane="toolchain"),
        Case("Q25be negative controls and fault-injected witness leak caught", _negative_controls_case, lane="toolchain"),
    ]
