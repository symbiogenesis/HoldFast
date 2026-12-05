# SPDX-License-Identifier: Apache-2.0
"""Tests for Rocq StagedPolymorphism proofs and 2LTT mode/effect-row specializer."""

from __future__ import annotations

import time
from dataclasses import replace

from tests.harness import TOOLS, Case, ensure
from toolchain import rocq_cache, solver_ledger
from toolchain.core_soundness import CoreProgram, CoreSoundnessChecker, CoreStep
from toolchain.modal_algebra import (
    CaptureSet,
    Locality,
    ModalChecker,
    ModalType,
    Portability,
    lower_surface_mode,
)
from toolchain.modal_inference import LatticeOp, ModeChoice, ModeOrder, compare_mode_solvers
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
    "instantiated_effect_row_accounts_for_body",
    "unconstrained_mode_cannot_mutate",
    "pure_instantiation_has_no_effects",
)


def _rocq_staged_polymorphism_proofs() -> None:
    rocq_source = (TOOLS / "rocq" / "staged_polymorphism.v").read_text(encoding="utf-8")
    solver_ledger.check_kernel_profile(rocq_source)
    ensure(not solver_ledger.ledger(rocq_source), "staged_polymorphism.v must declare zero axioms")
    reported_axioms, _, _ = rocq_cache.verify_gallina_units(
        [("staged_polymorphism.v", rocq_source.encode("utf-8"))],
        audit_imports=("staged_polymorphism",),
        theorem_refs=[f"StagedPolymorphism.{name}" for name in _STAGED_POLY_PROOFS],
        module_name="StagedPolymorphism",
        audit_filename="AuditStaged.v",
        prefix="holdfast-staged-",
    )
    ensure(not reported_axioms, f"rocqchk reported unexpected axioms: {reported_axioms}")
    checker = CoreSoundnessChecker()
    restored = checker.verify_program(_staged_mode_loan())
    ensure(restored.accepted, f"staged collection restoration failed: {restored.errors}")
    units = checker.verify_in_rocq((restored,))
    ensure(units == ("sync_core", "sync_core_prog_1"), f"staged collection replay omitted a unit: {units}")


def _staged_mode_loan() -> CoreProgram:
    return CoreProgram(
        name="StagedSpanWrite",
        initial_store={1: 7},
        initial_init={1: "Init"},
        held_auths=("AuthMemoryLoan", "AuthEffect"),
        declared_writes=(1,),
        steps=(
            CoreStep(label="callback_loan", kind="acquire_loan", loan_id=10, parent=1, duty_id=100),
            CoreStep(label="end_callback_loan", kind="close_loan", loan_id=10),
            CoreStep(label="write_after_callback", kind="write", loc=1, value=9),
        ),
    )


def _symbolic_staged_collection_modes() -> None:
    global_view = lower_surface_mode("in")
    local_view = lower_surface_mode("in", region_scoped=True)
    local_ref = lower_surface_mode("ref", region_scoped=True)
    owned = lower_surface_mode("owned")
    merged = local_view.join(local_ref)
    domains = {
        "span": (global_view, local_view, local_ref),
        "callback": (global_view, local_view, owned),
        "writer": (owned, local_ref),
        "result": (global_view, local_view, local_ref, merged),
    }
    span_callback = LatticeOp("join", "span", "callback")
    constraints = (
        ModeOrder(span_callback, "result"),
        ModeOrder("writer", span_callback),
        ModeOrder(LatticeOp("meet", "callback", "writer"), "span"),
        ModeOrder(local_ref, "span"),
    )
    comparison = compare_mode_solvers(domains, constraints)
    expected = frozenset({
        (local_ref, global_view, owned, merged),
        (local_ref, global_view, local_ref, merged),
        (local_ref, local_view, owned, merged),
        (local_ref, local_view, local_ref, merged),
        (local_ref, owned, owned, local_ref),
        (local_ref, owned, owned, merged),
        (local_ref, owned, local_ref, local_ref),
        (local_ref, owned, local_ref, merged),
    })
    ensure(comparison.direct == comparison.decision_diagram == comparison.saturated == expected,
           f"mode solvers disagree: {comparison}")
    ensure(
        comparison.propagation_passes > 1 and len(expected) < comparison.residual_candidates < 72,
        f"direct constraint propagation did not prune the staged workload: {comparison}",
    )
    ensure(0 < comparison.diagram_nodes < len(expected), f"decision diagram failed to share paths: {comparison}")
    ensure(comparison.saturated_orders > len(constraints), f"mode order did not saturate: {comparison}")

    capture = CaptureSet(frozenset({"span"}))
    checker = ModalChecker()
    specializer = StagingSpecializer()
    template = build_standard_map_template()
    for span, _, writer, result in comparison.direct:
        mode = "ref" if writer == local_ref else "owned"
        specialization = specializer.specialize(template, mode_arg=mode, effects_arg=template.max_effects)
        ensure(specialization.accepted and specialization.receipt is not None, f"mode failed staging: {mode}")
        env = {"span": ModalType("span", "mutable_ref", span)}
        local = checker.check_closure(declared_mode=result, captures=capture, env=env)
        escaping = replace(result, locality=Locality.GLOBAL, portability=Portability.PORTABLE)
        denied = checker.check_closure(declared_mode=escaping, captures=capture, env=env)
        ensure(local.accepted, "local checked capture was refused")
        ensure(
            {diagnostic.code for diagnostic in denied.diagnostics}
            == {"modal-local-capture-escape", "modal-nonportable-capture"},
            "mode solution permitted a local capability to escape",
        )
    ensure(not checker.check_disjoint_call(
        left_captures=capture, right_captures=capture, require_exclusive=True,
    ).accepted, "mode solution supplied exclusive access to overlapping captures")

    program = _staged_mode_loan()
    core = CoreSoundnessChecker()
    restored = core.verify_program(program)
    borrow, close, write = program.steps
    premature = core.verify_program(replace(program, steps=(borrow, write, close)))
    unauthorized = core.verify_program(replace(program, held_auths=("AuthEffect",)))
    ensure(
        restored.accepted and restored.final_store == {1: 9} and not restored.remaining_duties,
        "write after restoration was refused",
    )
    ensure(not premature.accepted and any("suspended" in error for error in premature.errors),
           "mode solution overrode the outstanding loan")
    ensure(not unauthorized.accepted and any("AuthMemoryLoan" in error for error in unauthorized.errors),
           "mode solution supplied missing memory authority")


def _symbolic_mode_boundaries() -> None:
    global_view = lower_surface_mode("in")
    local_view = lower_surface_mode("in", region_scoped=True)
    domains = {"unused": (global_view, local_view), "actual": (global_view, local_view)}
    reduced = compare_mode_solvers(domains, (ModeOrder("actual", global_view),))
    expected = frozenset({(global_view, global_view), (local_view, global_view)})
    ensure(reduced.direct == reduced.decision_diagram == reduced.saturated == expected and reduced.diagram_nodes == 1,
           f"a reduced branch discarded an unconstrained mode: {reduced}")
    conflict = compare_mode_solvers(domains, (ModeOrder(local_view, "actual"), ModeOrder("actual", global_view)))
    ensure(not (conflict.direct or conflict.decision_diagram or conflict.saturated),
           f"inconsistent bounds solved: {conflict}")

    # Removing a provisional binding after an empty elimination can either
    # discard it where permitted or justify its use at the body mode.
    provisional = ModeChoice(ModeOrder("unused", global_view), ModeOrder(local_view, "actual"))
    empty_case = compare_mode_solvers(domains, (provisional,))
    expected_empty = frozenset({(global_view, global_view), (global_view, local_view), (local_view, local_view)})
    ensure(empty_case.direct == empty_case.decision_diagram == empty_case.saturated == expected_empty,
           f"empty elimination lost an alternative: {empty_case}")
    ensure(empty_case.residual_alternatives == (provisional,), "disjunctive demand must stay explicit")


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
    ensure(v_map.accepted and v_map.receipt is not None
           and v_map.receipt.monomorphic_signature.endswith(" ~> reads, writes"),
           "MapSlice<ref, {reads, writes}> lost its specialized effect bound")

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
    edited_catalog = build_standard_library_templates()
    edited_catalog.pop("VecMap")
    ensure(build_standard_library_templates() == templates, "editing a template catalog changed the defaults")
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
        Case("symbolic staged collection mode solvers and resource refusals", _symbolic_staged_collection_modes),
        Case("symbolic mode reduction and inconsistent bounds", _symbolic_mode_boundaries),
    ]
