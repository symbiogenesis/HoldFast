# SPDX-License-Identifier: Apache-2.0
"""Tests for Rocq StagedPolymorphism proofs and 2LTT mode/effect-row specializer."""

from __future__ import annotations

import subprocess
import tempfile
import time
from pathlib import Path

from tests.harness import TOOLS, Case, ensure
from toolchain import proofenv, rocq_cache, solver_ledger
from toolchain.staged_poly import (
    EffectRow,
    StagedOp,
    StagedTemplate,
    StagingSpecializer,
    build_standard_get_template,
    build_standard_library_templates,
    build_standard_map_template,
    specialize_standard_library,
)

INDEPENDENT_CASES = True

_STAGED_POLY_PROOFS = (
    "stage_var_not_stage_free",
    "specialize_ty_stage_free",
    "erased_object_stage_free",
    "instantiate_preserves_typing",
    "effect_row_sub_monotonic",
    "unconstrained_mode_cannot_mutate",
    "pure_instantiation_has_no_effects",
)


def _rocq_staged_polymorphism_proofs() -> None:
    rocq_source = (TOOLS / "rocq" / "staged_polymorphism.v").read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_source)
    ensure(not solver_ledger.ledger(rocq_source), "staged_polymorphism.v must declare zero axioms")

    compiler = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory(prefix="holdfast-staged-") as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(
            directory,
            [("staged_polymorphism.v", rocq_source.encode("utf-8"))],
            compiler=compiler,
        )
        audit_file = directory / "AuditStaged.v"
        audit_lines = ["Require Import staged_polymorphism."]
        audit_lines.extend(
            f"Print Assumptions StagedPolymorphism.{name}." for name in _STAGED_POLY_PROOFS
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
        solver_ledger.audit(report.stdout, len(_STAGED_POLY_PROOFS), "StagedPolymorphism", ())
        reported_axioms = rocq_cache.check_kernel(directory, ["staged_polymorphism"])
        ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")


def _single_template_specializations_and_refusals() -> None:
    specializer = StagingSpecializer()
    get_tpl = build_standard_get_template()
    map_tpl = build_standard_map_template()

    v_in = specializer.specialize(get_tpl, mode_arg="in", effects_arg=EffectRow(frozenset({"reads"})))
    v_ref = specializer.specialize(get_tpl, mode_arg="ref", effects_arg=EffectRow(frozenset({"reads"})))
    if not v_in.accepted or v_in.receipt is None:
        raise AssertionError("Get<in> must specialize cleanly")
    if not v_ref.accepted or v_ref.receipt is None:
        raise AssertionError("Get<ref> must specialize cleanly")
    ensure(
        v_in.receipt.receipt_sha256 != v_ref.receipt.receipt_sha256,
        "distinct specializations must have distinct receipts",
    )

    v_map = specializer.specialize(
        map_tpl,
        mode_arg="ref",
        effects_arg=EffectRow(frozenset({"reads", "writes"})),
    )
    ensure(v_map.accepted, "MapSlice<ref, {reads, writes}> must specialize cleanly")

    bad_unconstrained = StagedTemplate(
        name="BadWrite",
        mode_param="m",
        allowed_modes=("in", "ref"),
        effect_param="E",
        max_effects=EffectRow(frozenset({"writes"})),
        ops=(StagedOp(kind="mut_write", mode_ref="m", explicit_effect="writes", target="self"),),
    )
    ok_sym, errors_sym = specializer.check_template(bad_unconstrained)
    ensure(not ok_sym and any("unconstrained mode parameter" in e for e in errors_sym), "bad mut allowed")

    bad_escape = specializer.specialize(
        get_tpl,
        mode_arg="in",
        effects_arg=EffectRow(frozenset({"reads", "writes"})),
    )
    ensure(not bad_escape.accepted, "effect escape above max_effects must be refused")

    edited_tpl = StagedTemplate(
        name="Get",
        mode_param="m",
        allowed_modes=("in", "ref", "owned"),
        effect_param="E",
        max_effects=EffectRow(frozenset({"reads"})),
        ops=get_tpl.ops,
    )
    v_edited = specializer.specialize(
        edited_tpl,
        mode_arg="in",
        effects_arg=EffectRow(frozenset({"reads"})),
    )
    if not v_edited.accepted or v_edited.receipt is None:
        raise AssertionError("edited Get failed")
    ensure(
        v_edited.receipt.receipt_sha256 != v_in.receipt.receipt_sha256,
        "template change must invalidate previous receipt digest",
    )


def _stdlib_templates_and_cache() -> None:
    templates = build_standard_library_templates()
    ensure(
        {"SpanGet", "SpanSlice", "SeqGet", "SlotsGet", "SlotsWrite", "VecGet", "VecMap"} <= set(templates),
        f"missing standard collection staged templates: {sorted(templates)}",
    )
    specializer = StagingSpecializer()
    t0 = time.perf_counter()
    first = specialize_standard_library(specializer)
    cold_s = time.perf_counter() - t0
    misses_after_first = specializer.cache_misses
    ensure(specializer.cache_hits == 0 and misses_after_first == len(first) and len(first) >= 20,
           f"unexpected initial stdlib specialization telemetry: hits={specializer.cache_hits}, misses={misses_after_first}")
    ensure(len({r.receipt_sha256 for r in first.values()}) == len(first),
           "distinct stdlib specializations collided on receipt digest")

    t1 = time.perf_counter()
    second = specialize_standard_library(specializer)
    warm_s = time.perf_counter() - t1
    ensure(first == second, "cached stdlib specialization receipts diverged")
    ensure(specializer.cache_hits == len(first) and specializer.cache_misses == misses_after_first,
           f"repeated stdlib specialization missed cache: hits={specializer.cache_hits}, misses={specializer.cache_misses}")
    ensure(warm_s <= cold_s * 2.0 + 1e-3, f"warm cache regressed ({warm_s} vs {cold_s})")

    # Mode and effect refusals on standard collection templates
    bad_slots_write = specializer.specialize(
        templates["SlotsWrite"],
        mode_arg="in",
        effects_arg=EffectRow(frozenset({"reads", "writes"})),
    )
    ensure(not bad_slots_write.accepted, "SlotsWrite<in> must be refused")
    for name in ("SpanGet", "SeqGet", "VecGet"):
        bad_eff = specializer.specialize(
            templates[name],
            mode_arg="in",
            effects_arg=EffectRow(frozenset({"reads", "writes"})),
        )
        ensure(not bad_eff.accepted, f"{name} with write effect escape must be refused")

    # Template edits must bypass stale cache hits
    misses_before_edit = specializer.cache_misses
    edited_span = StagedTemplate(
        name="SpanGet",
        mode_param="m",
        allowed_modes=("in", "ref"),
        effect_param="E",
        max_effects=EffectRow(frozenset({"reads"})),
        ops=templates["SpanGet"].ops,
    )
    v_edited = specializer.specialize(
        edited_span,
        mode_arg="in",
        effects_arg=EffectRow(frozenset({"reads"})),
    )
    ensure(v_edited.accepted and v_edited.receipt is not None and specializer.cache_misses == misses_before_edit + 1,
           "edited stdlib template unexpectedly hit previous cache entry")


def cases() -> list[Case]:
    return [
        Case(
            "Rocq StagedPolymorphism proofs under minimal CIC and rocqchk",
            _rocq_staged_polymorphism_proofs,
            lane="toolchain",
        ),
        Case(
            "2LTT mode/effect specialization, constraint refusals, and receipt invalidation",
            _single_template_specializations_and_refusals,
        ),
        Case(
            "standard-library staged templates, memoization cache, and refusals",
            _stdlib_templates_and_cache,
        ),
    ]
