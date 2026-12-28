# SPDX-License-Identifier: Apache-2.0
"""Recheck the retained [graded proofs](../rocq/graded_core_closure.v) using the authored laws."""

import re
from dataclasses import dataclass
from pathlib import Path
from tempfile import TemporaryDirectory

from tests.harness import ensure, raises
from toolchain import rocq_cache, solver_ledger


@dataclass(frozen=True)
class Subject:
    units: list[tuple[str, bytes]]
    bridge: str
    aliases: str
    module: str
    refs: tuple[str, ...]

    def verify(self) -> None:
        axioms, _, _ = rocq_cache.verify_gallina_units(
            self.units, audit_imports=(self.bridge, self.aliases), module_name=self.module, theorem_refs=self.refs,
        )
        ensure(not axioms, str(axioms))


# The [index adapter](fixtures/index_conversion.v) predates the from_NAME convention.
_INDEX = {
    "idx_norm_sound": "normalizer",
    "idx_eqb_sound": "comparator",
    "idx_conv_sound": "conversion",
    "idx_convb_sound": "checked_conversion",
    "ty_convb_sound": "checked_shapes",
    "ty_conv_refl": "reflexive_shapes",
    "ty_conv_sym": "symmetric_shapes",
    "ty_conv_trans": "transitive_shapes",
    "ty_conv_equiv": "equivalent_shapes",
    "vec_index_arith_conv": "vector_arithmetic",
}
_PREMISES = {
    "vec_conv_head_witness": "ty_convb_sound",
    "zero_demand_pure_binder_erased": "ty_demand_0 erasure_simulates_typed",
    "zero_demand_pure_binder_accounting": "ty_demand_0 erasure_simulates_typed",
}
_RETAINED = {
    "conv_preserves_demands", "weakening_k", "weakening_n", "subst_preserves_typing",
    "VecHasType_conv", "EnvHasType_nth", "ty_conv_vec_inv", "ty_conv_box_inv", "ty_conv_fun_inv",
    "val_nat_canonical", "val_bool_canonical", "val_vec_canonical", "val_box_canonical", "val_fun_canonical",
    "eval_safe", "closed_typed_never_stuck", "eval_val_typed", "EnvRel_nth", "erasure_simulates_typed",
    "erasure_preserves_val", "erasure_reflects_val", "erasure_preserves_timeout", "erasure_reflects_timeout",
    "erasure_respects_conv",
}


def _replay(source: str, replacements: dict[str, str]) -> tuple[bytes, list[str]]:
    """Keep complete declarations in inventory order, without rewriting a tactic or proposition."""
    sections = re.split(r"(?m)(?=^(?:Lemma|Theorem|Local Ltac|Inductive|Fixpoint|Definition|End) )", source)
    lines = [
        "From Stdlib Require Import List Arith.PeanoNat Bool.Bool Lia.",
        "Require Import graded_core_closure index_conversion demand_vectors term_renaming.",
        "Module Replayed.",
        "Import ListNotations GradedCoreClosure.",
    ]
    names: list[str] = []
    tactics: list[str] = []
    for section in sections:
        declaration = re.match(r"(Lemma|Theorem|Local Ltac) (\w+)\b", section)
        if not declaration:
            continue
        kind, name = declaration.groups()
        if kind == "Local Ltac":
            tactics.append(name)
            lines.append(section)
            continue
        names.append(name)
        goal = f"ltac:(let t := type of GradedCoreClosure.{name} in exact t)"
        if name in _RETAINED:
            lines.append(section)
            lines.append(f"Definition check_{name} : {goal} := {name}.")
        else:
            ensure(name in replacements, f"no replacement for {name}")
            args = _PREMISES.get(name, "")
            lines.append(f"Definition {name} : {goal} := {replacements[name]} {args}.")
    ensure(tactics == ["len_u", "um_split"], f"changed local tactics: {tactics}")
    ensure(len(names) == len(set(names)) == 78 and len(replacements) == 54
           and set(names) == replacements.keys() | _RETAINED, "changed graded proof coverage")
    lines.append(f"Definition inventory := ({', '.join(names)}).")
    lines.append("End Replayed.")
    return "\n".join(lines).encode(), names


def _check_origins(report: str, names: list[str]) -> None:
    """Identify even a transitive dependency on an original opaque proof."""
    ensure("Opaque constants:" in report and "Replayed.subst_preserves_typing" in report
           and "Replayed.erasure_simulates_typed" in report, "missing transitive proof report")
    original = set(re.findall(r"\bGradedCoreClosure\.(\w+)\b", report)).intersection(names)
    ensure(not original, f"original proof used: {sorted(original)}")


def _compile(directory: Path, stem: str, script: str) -> str:
    result = rocq_cache.compile_cached_unit(directory, f"{stem}.v", script.encode(), use_default_cache=False)
    ensure(result.returncode == 0, result.stderr)
    return result.stdout


def replay(*subjects: Subject) -> None:
    units: dict[str, bytes] = {}
    refs: list[str] = []
    replacements = {name: f"IndexConversion.{member}" for name, member in _INDEX.items()}
    for subject in subjects:
        for filename, contents in subject.units:
            ensure(units.setdefault(filename, contents) == contents, f"conflicting locked unit {filename}")
        for ref in subject.refs:
            if ".from_" in ref:
                name = ref.split(".from_")[1]
                ensure(name not in replacements, f"duplicate proof for {name}")
                replacements[name] = ref
            refs.append(f"{subject.aliases}.{ref}" if ref.startswith("hf") else f"{subject.bridge}.{ref}")
    units["Replay.v"], names = _replay(units["graded_core_closure.v"].decode(), replacements)
    refs.extend(f"Replay.Replayed.{name}" for name in names)
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        rocq_cache.materialize_units(directory, list(units.items()), use_default_cache=False)
        audit = _compile(directory, "Audit", "Require Replay.\n" + "\n".join(
            f"Print Assumptions {ref}." for ref in refs
        ))
        solver_ledger.audit(audit, len(refs), "Replayed", ())
        origins = _compile(directory, "Origins", "Require Replay.\nPrint Opaque Dependencies Replay.Replayed.inventory.")
        _check_origins(origins, names)
        # Swap exactly one result for the original axiom-free proof. Both
        # aggregates must check at precisely the same type.
        swapped = ", ".join(
            "graded_core_closure.GradedCoreClosure.weakening_n" if name == "weakening_n"
            else f"Replay.Replayed.{name}" for name in names
        )
        control = _compile(directory, "Control", (
            "Require Replay.\n"
            "Definition fallback : ltac:(let t := type of Replay.Replayed.inventory in exact t) "
            f":= ({swapped}).\nPrint Opaque Dependencies fallback."
        ))
        with raises(AssertionError) as rejected:
            _check_origins(control, names)
        ensure("weakening_n" in str(rejected.exception), "missed proof substitution")
        ensure(not rocq_cache.check_kernel(directory, [Path(file).stem for file in units], use_cache=False),
               "unexpected assumptions in the combined replay")
