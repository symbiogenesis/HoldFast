# SPDX-License-Identifier: Apache-2.0
"""Qualify the closed graded core (Q25fd) against all five limits in
[mechanized core review](../../docs/extensions/graded-foundation.md#mechanized-core-review).

Audits:
- [graded_core_closure.v](../rocq/graded_core_closure.v) for Rows 1-3
  (index conversion, 3-way stuck-vs-fuel safety, bidirectional CBV erasure,
  and refusal lemmas),
- every tracked ``tools/rocq/*.v`` source for minimal CIC profile compliance,
  empty solver-trust ledger, and deterministic SHA-256 binding of
  ``graded_cbv_span_carrier`` to
  [test_holdfast_graded_cbv.py](../tests/test_holdfast_graded_cbv.py) /
  ``elaborate_types._PRELUDE`` (Row 4),
- theorem-level positioning against GrTT, GraD, and Abel-Danielsson-Eriksson
  in [verification strategy](../../docs/assurance/verification-strategy.md#reading-the-graded-type-claims)
  (Row 5).
"""

from __future__ import annotations

import argparse
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import cast

from toolchain import (
    arena_placement,
    corpus,
    elaborate,
    elaborate_types,
    first_slice,
    lower_bound,
    native_packet_replay,
    native_payload_replay,
    native_service_replay,
    native_slot_replay,
    native_stage0_opt,
    native_stage0_opt_replay,
    proofenv,
    rocq_audit_shadow,
    rocq_cache,
    solver_ledger,
)
from toolchain import (
    parser as holdfast_parser,
)
from toolchain.hashing import file_sha256, sha256_bytes

CLOSURE_UNIT = "graded_core_closure"
CLOSURE_MODULE = "GradedCoreClosure"
CARRIER_UNIT = "graded_cbv_span_carrier"

AUDITED_THEOREMS: tuple[str, ...] = (
    "idx_norm_sound",
    "idx_conv_sound",
    "idx_convb_sound",
    "ty_convb_sound",
    "ty_conv_equiv",
    "vec_index_arith_conv",
    "conv_preserves_demands",
    "zero_type_use_irrelevance",
    "subst_preserves_typing",
    "closed_typed_never_stuck",
    "eval_val_typed",
    "erasure_preserves_val",
    "erasure_reflects_val",
    "erasure_preserves_timeout",
    "erasure_reflects_timeout",
    "erasure_respects_conv",
    "zero_demand_pure_binder_erased",
    "zero_demand_pure_binder_accounting",
    "demand_changing_conv_refused",
    "seeded_fault_is_stuck_not_timeout",
    "vec_conv_head_witness",
    "divergent_loop_witness",
)


def carrier_bytes() -> bytes:
    """Return the deterministic Gallina prelude bytes for ``graded_cbv_span_carrier``."""
    return elaborate_types._PRELUDE.encode("utf-8")


def carrier_sha256() -> str:
    """Return the expected SHA-256 hex digest of ``graded_cbv_span_carrier.v``."""
    return sha256_bytes(carrier_bytes())


def verify_carrier_digest(path: Path, expected_sha256: str | None = None) -> str:
    """Verify ``path`` exists and matches ``expected_sha256`` (default: ``carrier_sha256()``)."""
    expected = carrier_sha256() if expected_sha256 is None else expected_sha256
    if not path.is_file():
        raise FileNotFoundError(f"missing {CARRIER_UNIT} artifact: {path}")
    actual = file_sha256(path)
    if actual != expected:
        raise ValueError(
            f"{CARRIER_UNIT} SHA-256 mismatch at {path}: expected {expected}, got {actual}"
        )
    return actual


def _tracked_rocq_files(root: Path) -> list[str]:
    """List tracked ``tools/rocq/*.v`` relative paths, including staged files."""
    env = corpus.git_environment(root)
    result = subprocess.run(
        ["git", "-C", str(root), "ls-files", "-z", "--", "tools/rocq/*.v"],
        env=env,
        capture_output=True,
        check=False,
        timeout=30,
    )
    if result.returncode == 0 and result.stdout:
        paths = sorted(
            item.decode("utf-8")
            for item in result.stdout.split(b"\0")
            if item
        )
        closure_rel = f"tools/rocq/{CLOSURE_UNIT}.v"
        if closure_rel not in paths and (root / closure_rel).is_file():
            paths.append(closure_rel)
            paths.sort()
        return paths
    rocq_dir = root / "tools" / "rocq"
    return sorted(f"tools/rocq/{p.name}" for p in rocq_dir.glob("*.v"))


def _toposort_rocq_units(sources: dict[str, bytes]) -> list[str]:
    """Order generated and tracked units together by local ``Require`` edges."""
    stem_to_rel: dict[str, str] = {}
    for rel in sources:
        stem = Path(rel).stem
        if stem in stem_to_rel:
            raise ValueError(f"duplicate Rocq unit stem {stem!r}: {stem_to_rel[stem]} vs {rel}")
        stem_to_rel[stem] = rel

    deps: dict[str, list[str]] = {}
    for rel, data in sources.items():
        stem = Path(rel).stem
        text = data.decode("utf-8")
        deps[stem] = [
            imp
            for imp in solver_ledger.unit_imports(text)
            if imp in stem_to_rel and imp != stem
        ]

    state: dict[str, int] = {}
    ordered: list[str] = []

    def visit(stem: str) -> None:
        cur = state.get(stem, 0)
        if cur == 2:
            return
        if cur == 1:
            raise ValueError(f"cyclic Rocq unit dependency involving {stem}")
        state[stem] = 1
        for dep in sorted(deps[stem]):
            visit(dep)
        state[stem] = 2
        ordered.append(stem_to_rel[stem])

    for rel in sorted(sources):
        visit(Path(rel).stem)
    return ordered


def _provider_gallina(root: Path, relative: str) -> bytes:
    source = holdfast_parser.read_source(root / relative)
    with holdfast_parser.cached_build(root) as compiled:
        parsed = holdfast_parser.parse_source(compiled, source, surface=True)
    generated = elaborate.elaborate(source, parsed).gallina
    if solver_ledger.ledger(generated):
        raise ValueError(f"{relative} declares solver-trust axioms")
    return generated.encode("utf-8")


def bounded_bytes_gallina(root: Path) -> bytes:
    """Build the [collection laws](../rocq/bounded_collections.v) against the public provider alone."""
    return _provider_gallina(root, "examples/math-packages/collections/v1/Bytes.hf")


def fifo_jobs_gallina(root: Path) -> bytes:
    """Bind the [FIFO transfer](../rocq/fifo_job_transfer.v) to the record-slot client."""
    return _provider_gallina(root, "examples/fifo_jobs.hf")


def rain_gallina(root: Path) -> bytes:
    """Check both rain proofs against the [shared operations](../tests/fixtures/rain.hf)."""
    return _provider_gallina(root, "tools/tests/fixtures/rain.hf")


def bounded_words_gallina() -> bytes:
    """Replay word arithmetic in the [FIFO proof](../rocq/bounded_fifo.v) using the provider's types."""
    return ("Require Import bounded_bytes.\nImport HoldFast_Collections_Bytes.\n"
            + elaborate_types._EXTENT_PRELUDE + elaborate_types._WORD_REPLAY_PRELUDE).encode()


def replay_full_rocq_tree(root: Path) -> dict[str, object]:
    """Compile every tracked ``tools/rocq/*.v`` unit from a clean temp dir and audit via ``rocqchk``."""
    t_start = time.perf_counter()
    tracked = _tracked_rocq_files(root)
    if not tracked:
        raise RuntimeError(f"no tools/rocq/*.v files found under {root}")

    expected_sha256 = carrier_sha256()
    carrier_src = carrier_bytes()
    arena_src = arena_placement.Checker(root).gallina.encode()
    packet_src = first_slice.packet_gallina(root)
    search_src = lower_bound.word_prelude()
    collection_src = bounded_bytes_gallina(root)
    jobs_src = fifo_jobs_gallina(root)
    rain_src = rain_gallina(root)
    words_src = bounded_words_gallina()
    service, slots_src = native_slot_replay.project_source(root)
    service_ir = cast("native_service_replay.Row", service["erased_ir"])
    payload_src = native_payload_replay.project(service_ir)
    service_src = native_service_replay.project(service_ir)
    _, validator_src = native_packet_replay.project_source(root)
    generated = {
        f"{CARRIER_UNIT}.v": carrier_src,
        "ArenaSource.v": arena_src,
        "FirstSlice.v": packet_src,
        "Rain.v": rain_src,
        "WordSearchPrelude.v": search_src,
        "bounded_bytes.v": collection_src,
        "bounded_words.v": words_src,
        "fifo_jobs.v": jobs_src,
        "emitted_slots.v": slots_src,
        "emitted_packet.v": validator_src,
        "emitted_payload.v": payload_src,
        "emitted_service.v": service_src,
    }
    for path in (native_stage0_opt._FIRST_SLICE_PATH, native_stage0_opt._COPY_SERVICE_PATH):
        _, units, _ = native_stage0_opt_replay.project_client(root, path, native_stage0_opt.optimize_stage0_ir)
        for name, data in units:
            if generated.setdefault(name, data) != data:
                raise ValueError(f"optimizer target differs from the standalone projection for {name}")
    for name, data in generated.items():
        if solver_ledger.ledger(data.decode()):
            raise ValueError(f"{name} introduces solver assumptions")
    sources = generated | {rel: (root / rel).read_bytes() for rel in tracked}
    ordered_rels = _toposort_rocq_units(sources)
    compiler = [*proofenv.rocq_command(), "-q"]
    solver_ledger.check_prover_flags(compiler)

    with tempfile.TemporaryDirectory(prefix="holdfast-q25fd-full-tree-") as tmp:
        tmp_dir = Path(tmp)
        carrier_path = tmp_dir / f"{CARRIER_UNIT}.v"
        carrier_path.write_bytes(carrier_src)
        verified_sha256 = verify_carrier_digest(carrier_path, expected_sha256)
        if verified_sha256 != expected_sha256:
            raise ValueError(
                f"{CARRIER_UNIT} SHA-256 mismatch: expected {expected_sha256}, got {verified_sha256}"
            )

        units = [(Path(rel).name, sources[rel]) for rel in ordered_rels]

        rocq_cache.materialize_units(tmp_dir, units, compiler=compiler)
        unit_names = [Path(name).stem for name, _ in units]
        rocqchk_axioms = rocq_cache.check_kernel(
            tmp_dir,
            unit_names,
            allowed_axioms=(),
        )
        if rocqchk_axioms:
            raise ValueError(
                f"full-tree rocqchk reported unexpected axioms: {rocqchk_axioms!r}"
            )

    elapsed_s = round(time.perf_counter() - t_start, 3)
    return {
        "unit_count": len(unit_names),
        "tracked_count": len(tracked),
        "unit_names": unit_names,
        "carrier_sha256": expected_sha256,
        "arena_source_sha256": sha256_bytes(arena_src),
        "first_slice_gallina_sha256": sha256_bytes(packet_src),
        "rain_gallina_sha256": sha256_bytes(rain_src),
        "word_search_prelude_sha256": sha256_bytes(search_src),
        "bounded_bytes_gallina_sha256": sha256_bytes(collection_src),
        "bounded_words_gallina_sha256": sha256_bytes(words_src),
        "fifo_jobs_gallina_sha256": sha256_bytes(jobs_src),
        "emitted_slots_sha256": sha256_bytes(slots_src),
        "emitted_packet_sha256": sha256_bytes(validator_src),
        "emitted_payload_sha256": sha256_bytes(payload_src),
        "emitted_service_sha256": sha256_bytes(service_src),
        "packet_probe_sha256": sha256_bytes(generated["packet_probe.v"]),
        "slots_probe_sha256": sha256_bytes(generated["slots_probe.v"]),
        "packet_effects_sha256": sha256_bytes(generated["packet_effects.v"]),
        "slots_effects_sha256": sha256_bytes(generated["slots_effects.v"]),
        "rocqchk_axioms": rocqchk_axioms,
        "elapsed_s": elapsed_s,
    }


def audit_rocq_tree(root: Path, *, shadow: Path | None = None) -> dict[str, object]:
    """Audit every tracked ``tools/rocq/*.v`` against the minimal CIC profile and empty ledger."""
    tracked = _tracked_rocq_files(root)
    if not tracked:
        raise RuntimeError(f"no tools/rocq/*.v files found under {root}")
    sources = {rel: (root / rel).read_bytes() for rel in tracked}
    configured = os.environ.get(rocq_audit_shadow.ENV, "")
    if shadow is None and configured != "":
        shadow = Path(configured)
    if shadow is not None:
        return rocq_audit_shadow.observe(shadow, sources, _audit_sources)
    return _audit_sources(sources)


def _audit_sources(sources: dict[str, bytes]) -> dict[str, object]:
    carrier_importers: list[str] = []
    arena_importers: list[str] = []
    packet_importers: list[str] = []
    rain_importers: list[str] = []
    search_importers: list[str] = []
    collection_importers: list[str] = []
    fifo_importers: list[str] = []
    job_importers: list[str] = []
    slot_importers: list[str] = []
    validator_importers: list[str] = []
    payload_importers: list[str] = []
    service_importers: list[str] = []
    packet_probe_importers: list[str] = []
    slots_probe_importers: list[str] = []
    for rel, data in sources.items():
        text = data.decode("utf-8").replace("\r\n", "\n").replace("\r", "\n")
        entries = solver_ledger.ledger(text)
        if entries:
            raise ValueError(f"{rel} declares unexpected solver-trust axioms: {entries!r}")
        imports = solver_ledger.unit_imports(text)
        if CARRIER_UNIT in imports:
            carrier_importers.append(rel)
        if "ArenaSource" in imports:
            arena_importers.append(rel)
        if "FirstSlice" in imports:
            packet_importers.append(rel)
        if "Rain" in imports:
            rain_importers.append(rel)
        if "WordSearchPrelude" in imports:
            search_importers.append(rel)
        if "bounded_bytes" in imports:
            collection_importers.append(rel)
        if "bounded_words" in imports:
            fifo_importers.append(rel)
        if "fifo_jobs" in imports:
            job_importers.append(rel)
        if "emitted_slots" in imports:
            slot_importers.append(rel)
        if "emitted_packet" in imports:
            validator_importers.append(rel)
        if "emitted_payload" in imports:
            payload_importers.append(rel)
        if "emitted_service" in imports:
            service_importers.append(rel)
        if "packet_probe" in imports:
            packet_probe_importers.append(rel)
        if "slots_probe" in imports:
            slots_probe_importers.append(rel)
    importers = set(carrier_importers).union(
        packet_importers, rain_importers, search_importers, collection_importers, fifo_importers, slot_importers,
        validator_importers, payload_importers, service_importers, arena_importers, job_importers,
        packet_probe_importers, slots_probe_importers,
    )
    return {
        "tracked_count": len(sources),
        "tracked_files": list(sources),
        "carrier_importers": carrier_importers,
        "arena_source_importers": arena_importers,
        "first_slice_importers": packet_importers,
        "rain_importers": rain_importers,
        "word_search_importers": search_importers,
        "bounded_bytes_importers": collection_importers,
        "bounded_words_importers": fifo_importers,
        "fifo_jobs_importers": job_importers,
        "emitted_slots_importers": slot_importers,
        "emitted_packet_importers": validator_importers,
        "emitted_payload_importers": payload_importers,
        "emitted_service_importers": service_importers,
        "packet_probe_importers": packet_probe_importers,
        "slots_probe_importers": slots_probe_importers,
        "self_contained_count": len(sources) - len(importers),
        "kernel_profile": "minimal-cic-clean",
        "solver_trust_axioms": 0,
    }


def _check_carrier_refusals(root: Path, *, replay_rocq: bool) -> dict[str, bool]:
    """Verify missing and altered ``graded_cbv_span_carrier`` artifacts are refused."""
    expected = carrier_sha256()
    with tempfile.TemporaryDirectory(prefix="holdfast-carrier-audit-") as tmp:
        tmp_dir = Path(tmp)
        carrier_path = tmp_dir / f"{CARRIER_UNIT}.v"

        # 1. Missing carrier file must be refused.
        missing_refused = False
        try:
            verify_carrier_digest(carrier_path, expected)
        except FileNotFoundError:
            missing_refused = True
        if not missing_refused:
            raise AssertionError("expected FileNotFoundError for missing carrier")

        # 2. Deterministic generation matches expected SHA-256.
        carrier_path.write_bytes(carrier_bytes())
        if verify_carrier_digest(carrier_path, expected) != expected:
            raise AssertionError("deterministic carrier digest check failed")

        # 3. Altered carrier bytes must be refused.
        carrier_path.write_bytes(carrier_bytes() + b"\n(* tampered *)\n")
        altered_refused = False
        try:
            verify_carrier_digest(carrier_path, expected)
        except ValueError:
            altered_refused = True
        if not altered_refused:
            raise AssertionError("expected ValueError for altered carrier digest")

        # 4. Under native replay, compiling a carrier-dependent unit without the carrier fails.
        rocq_missing_refused = False
        if replay_rocq:
            probe_dir = tmp_dir / "missing-carrier-probe"
            probe_dir.mkdir()
            compiler = [*proofenv.rocq_command(), "-q"]
            solver_ledger.check_prover_flags(compiler)
            # Materialize prerequisites of graded_cbv_span EXCEPT graded_cbv_span_carrier.
            prereqs = [
                (f"{name}.v", (root / "tools" / "rocq" / f"{name}.v").read_bytes())
                for name in ("graded_pure", "graded_domains", "graded_cbv")
            ]
            rocq_cache.materialize_units(probe_dir, prereqs, compiler=compiler)
            (probe_dir / "graded_cbv_span.v").write_bytes(
                (root / "tools" / "rocq" / "graded_cbv_span.v").read_bytes()
            )
            fail = subprocess.run(
                [*compiler, "graded_cbv_span.v"],
                cwd=probe_dir,
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
                timeout=180,
            )
            rocq_missing_refused = fail.returncode != 0 and CARRIER_UNIT in (fail.stderr + fail.stdout)
            if not rocq_missing_refused:
                raise AssertionError(
                    "expected graded_cbv_span.v compilation to fail without graded_cbv_span_carrier"
                )

    return {
        "missing_carrier_refused": missing_refused,
        "altered_carrier_refused": altered_refused,
        "rocq_missing_carrier_refused": rocq_missing_refused,
    }


def prior_work_comparison() -> list[dict[str, object]]:
    """Return the theorem-level positioning table for Row 5 (GrTT, GraD, and ADE)."""
    return [
        {
            "theorem": "idx_norm_sound / idx_conv_sound / vec_index_arith_conv",
            "status": "holdfast-specific",
            "fragment": "Indexed graded CBV calculus (IVar | INat | IAdd | IMul over ic : nat)",
            "hypotheses": "Decidable normalized index arithmetic without general term-in-type evaluation",
            "grtt_gerty": "GrTT proves normalization on paper for full dependent types; Gerty prototype relies on unverified external SMT",
            "grad": "GraD Coq mechanization covers selected non-indexed syntax only",
            "abel_danielsson_eriksson": "ADE Agda mechanization proves decidable definitional equality for a full dependent type theory without HoldFast index-carrier restriction",
        },
        {
            "theorem": "conv_preserves_demands / demand_changing_conv_refused",
            "status": "holdfast-specific",
            "fragment": "Dual computation (u) and type-use (v) demand vectors under ty_conv",
            "hypotheses": "ty_wf ic B, ty_conv A B, and ty_demand ic B = v",
            "grtt_gerty": "GrTT separates subject and type grades on paper; no mechanized Coq/Rocq demand-preservation conversion theorem",
            "grad": "GraD discards type-use demand rows in runtime heap semantics",
            "abel_danielsson_eriksson": "ADE tracks a single grade vector in Agda rather than HoldFast's split (u, v) demand rows",
        },
        {
            "theorem": "subst_preserves_typing",
            "status": "re-mechanized",
            "fragment": "Simultaneous depth-k term substitution updating demand vectors via subst_demand",
            "hypotheses": "HasType ic (G_hi ++ (qs, qts, S) :: G_lo) u v t B and HasType ic G_lo u_s v_s s S",
            "grtt_gerty": "Re-mechanizes GrTT's paper substitution lemma for HoldFast's indexed HasType judgment",
            "grad": "Parallels GraD's Coq substitution for selected syntax, but within Rocq minimal CIC (predicative universes)",
            "abel_danielsson_eriksson": "Parallels ADE's Agda substitution lemma inside a distinct Martin-Lof Agda formulation",
        },
        {
            "theorem": "zero_type_use_irrelevance",
            "status": "re-mechanized",
            "fragment": "Type-use demand vector ty_demand over idx and Ty",
            "hypotheses": "k < n and nth k (ty_demand n A) 0 = 0",
            "grtt_gerty": "Extends graded_type_irrelevance.v / graded_core_metatheory.v to conversion-equipped indexed types",
            "grad": "No separate type-use irrelevance theorem in GraD",
            "abel_danielsson_eriksson": "ADE proves extraction irrelevance for computation erasure rather than HoldFast's separate type-use substitution skipping",
        },
        {
            "theorem": "closed_typed_never_stuck / eval_val_typed / seeded_fault_is_stuck_not_timeout",
            "status": "holdfast-specific",
            "fragment": "3-way CBV evaluator (EvalVal | EvalOutOfFuel | EvalStuck) with TmFix and TVec",
            "hypotheses": "Closed well-typed HasType 0 [] [] [] t A at arbitrary fuel k : nat",
            "grtt_gerty": "Gerty models CBN/normalization on paper; no mechanized 3-way CBV progress/preservation",
            "grad": "GraD Coq mechanization uses Type : Type and notes ordinary progress/preservation does not cover usage",
            "abel_danielsson_eriksson": "ADE proves normalization in Agda for terminating restricted modalities without a fuel-vs-stuck CBV evaluator",
        },
        {
            "theorem": "erasure_preserves_val / erasure_reflects_val / erasure_preserves_timeout / erasure_reflects_timeout / zero_demand_pure_binder_accounting",
            "status": "holdfast-specific",
            "fragment": "Bidirectional step-exact CBV erasure with explicit zero-demand pure binder EUnit accounting",
            "hypotheses": "HasType 0 [] [] [] t A at fuel k : nat; pure-value zero-demand binders satisfy is_pure_val rhs && var_unused 0 body",
            "grtt_gerty": "GrTT/Gerty do not mechanize bidirectional CBV termination/timeout reflection",
            "grad": "GraD heap semantics does not prove bidirectional erased timeout reflection",
            "abel_danielsson_eriksson": "ADE proves extraction soundness in Agda for Nat-typed terminating programs with no erased weak-pair matching; HoldFast proves both value and timeout reflection for CBV at exact fuel k",
        },
    ]


def qualify_graded_core_closure(
    root: Path,
    *,
    replay_rocq: bool = True,
    full_tree: bool = False,
    shadow_audit: Path | None = None,
) -> dict[str, object]:
    """Run all five Q25fd closure checks and return a structured qualification report."""
    closure_path = root / "tools" / "rocq" / f"{CLOSURE_UNIT}.v"
    if not closure_path.is_file():
        raise FileNotFoundError(f"missing closure Rocq module: {closure_path}")

    closure_source = closure_path.read_text(encoding="utf-8")
    if solver_ledger.ledger(closure_source):
        raise ValueError(f"{CLOSURE_UNIT}.v must not declare solver-trust axioms")

    rocq_tree_audit = audit_rocq_tree(root, shadow=shadow_audit)
    expected_carrier_digest = carrier_sha256()
    carrier_refusals = _check_carrier_refusals(root, replay_rocq=replay_rocq)

    rocq_replay: dict[str, object]
    seeded_controls_verified = False
    if replay_rocq:
        theorem_refs = [f"{CLOSURE_MODULE}.{name}" for name in AUDITED_THEOREMS]
        reported_axioms, compile_ns, chk_ns = rocq_cache.verify_gallina_units(
            [(f"{CLOSURE_UNIT}.v", closure_source.encode("utf-8"))],
            audit_imports=(CLOSURE_UNIT,),
            theorem_refs=theorem_refs,
            module_name=CLOSURE_MODULE,
            allowed_axioms=(),
            prefix="holdfast-q25fd-",
        )
        # Also verify concrete negative control probes against compiled GradedCoreClosure.
        probe_source = "\n".join([
            "From Stdlib Require Import List.",
            f"Require Import {CLOSURE_UNIT}.",
            f"Import ListNotations {CLOSURE_MODULE}.",
            "Example probe_demand_change_refused : check_conv_demands 0 [1] [2] [] [] TNat TNat = false := eq_refl.",
            "Example probe_seeded_fault_stuck : eval 1 [] seeded_fault_term = EvalStuck := eq_refl.",
            "Example probe_vec_arith_convb : ty_convb (TVec TNat (IAdd (INat 1) (INat 1))) (TVec TNat (INat 2)) = true := eq_refl.",
            "",
        ])
        probe_axioms, _, _ = rocq_cache.verify_gallina_units(
            [
                (f"{CLOSURE_UNIT}.v", closure_source.encode("utf-8")),
                ("graded_core_closure_probes.v", probe_source.encode("utf-8")),
            ],
            audit_imports=("graded_core_closure_probes",),
            theorem_refs=(
                "probe_demand_change_refused",
                "probe_seeded_fault_stuck",
                "probe_vec_arith_convb",
            ),
            module_name="graded_core_closure_probes",
            allowed_axioms=(),
            prefix="holdfast-q25fd-probe-",
        )
        if probe_axioms:
            raise AssertionError(f"unexpected axioms in negative control probes: {probe_axioms!r}")
        seeded_controls_verified = True
        rocq_replay = {
            "replayed": True,
            "audited_theorems": list(AUDITED_THEOREMS),
            "audited_theorem_count": len(AUDITED_THEOREMS),
            "print_assumptions_axioms": reported_axioms,
            "rocqchk_axioms": reported_axioms,
            "compile_ns": compile_ns,
            "rocqchk_ns": chk_ns,
        }
    else:
        rocq_replay = {
            "replayed": False,
            "audited_theorems": list(AUDITED_THEOREMS),
            "audited_theorem_count": len(AUDITED_THEOREMS),
        }

    full_tree_replay: dict[str, object]
    if replay_rocq and full_tree:
        full_tree_replay = {
            "replayed": True,
            **replay_full_rocq_tree(root),
        }
    else:
        full_tree_replay = {"replayed": False}

    comparison = prior_work_comparison()
    return {
        "unit": CLOSURE_UNIT,
        "module": CLOSURE_MODULE,
        "line_count": len(closure_source.splitlines()),
        "carrier_unit": CARRIER_UNIT,
        "carrier_generator": "toolchain.elaborate_types._PRELUDE",
        "carrier_sha256": expected_carrier_digest,
        "rocq_tree_audit": rocq_tree_audit,
        "negative_controls": {
            **carrier_refusals,
            "seeded_controls_verified": seeded_controls_verified,
            "seeded_fault_theorem": "seeded_fault_is_stuck_not_timeout",
            "demand_changing_conv_theorem": "demand_changing_conv_refused",
        },
        "rocq_replay": rocq_replay,
        "full_tree_replay": full_tree_replay,
        "prior_work_comparison": comparison,
    }


def _parse_args(argv: list[str] | None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Qualify Q25fd mechanized graded core closure and clean-tree Rocq audit."
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=Path(__file__).resolve().parents[2],
        help="Repository root path (defaults to current checkout root).",
    )
    parser.add_argument(
        "--no-rocq", "--no-replay-rocq",
        dest="replay_rocq", action="store_false",
        help="Run static Rocq profile, carrier digest, and prior-work checks without invoking rocq/rocqchk.",
    )
    parser.add_argument(
        "--full-tree",
        action="store_true",
        help="Compile and rocqchk-verify every tracked tools/rocq/*.v unit from a clean temp dir.",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit the qualification report as formatted JSON.",
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    """CLI entry point for Q25fd graded core closure qualification."""
    import json

    args = _parse_args(argv)
    report = qualify_graded_core_closure(
        args.root.resolve(),
        replay_rocq=args.replay_rocq,
        full_tree=args.full_tree,
    )
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        rocq_info = cast("dict[str, object]", report["rocq_replay"])
        tree_info = cast("dict[str, object]", report["rocq_tree_audit"])
        full_tree_info = cast("dict[str, object]", report["full_tree_replay"])
        importers = cast("list[str]", tree_info["carrier_importers"])
        digest = cast("str", report["carrier_sha256"])
        full_tree_suffix = (
            f", full_tree={full_tree_info['unit_count']} ({full_tree_info['elapsed_s']}s)"
            if full_tree_info["replayed"]
            else ""
        )
        print(
            f"Q25fd {report['module']} ({report['line_count']} lines): "
            f"tracked_v={tree_info['tracked_count']}, "
            f"carrier_importers={len(importers)}, "
            f"carrier_sha256={digest[:12]}..., "
            f"replayed={rocq_info['replayed']}{full_tree_suffix}"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
