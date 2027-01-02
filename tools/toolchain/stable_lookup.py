# SPDX-License-Identifier: Apache-2.0
"""Replay an [independent caller](../../docs/language/first-release.md#composing-sort-and-lookup) with both sorting networks."""

import re
import shutil
import tempfile
from pathlib import Path
from time import perf_counter_ns

from toolchain import (
    elaborate_types,
    packages,
    rocq_cache,
    solver_ledger,
    stable_lookup_link,
    stable_lookup_native,
)
from toolchain.elaborate_pairs import pair_prelude
from toolchain.elaborate_types import CheckedElaboration
from toolchain.hashing import sha256_bytes
from toolchain.lookup_feedback import other_network
from toolchain.package_navigation import Navigation

_PROOFS = ("lookup_cut_status", "lookup_cut_hit", "lookup_cut_miss", "lookup_cut_refusal",
           "lookup_cut_example", "lookup_cut_readable", "lookup_cut_access", "lookup_cut_backing",
           "lookup_cut_backed_hit", "lookup_cut_backed_miss")


def _binding(modules: dict[str, CheckedElaboration]) -> bytes:
    lines = ["Require Import settings_backing."]
    names: list[str] = []
    for name in (
        "Prepare", "Prepare_post_keys", "Prepare_post_values", "Locate",
        "LookupCut", "LookupCut_post_keys", "LookupCut_post_values",
        *(f"Prepare_ensures_{i}" for i in range(5)),
        *(f"Locate_ensures_{i}" for i in range(3)),
        *(f"Prepare_restores_{i}_{field}" for i in range(2) for field in ("Length", "Tag", "PermRead")),
        *(f"Prepare_restores_{i}_{field}" for i in range(2) for field in ("Base", "PermWrite")),
    ):
        source = modules["Client.Resolve" if name.startswith("LookupCut") else "Settings.Lookup"]
        unit = source.proof_unit
        if unit is None:
            raise ValueError("missing linked unit")
        dependency = f"Require {unit.name}."
        if dependency not in lines:
            lines.append(dependency)
        export, = re.findall(rf"^Definition (holdfast_m[a-f0-9]+_[a-f0-9]+_d[0-9]+_{name}) :", source.gallina, re.MULTILINE)
        names.append(f"{unit.name}.{unit.module}.{export}")
    lines.append("Definition verified : Contract := bind " + "\n  ".join(names)
                 + "\n  (fun k v q => conj eq_refl (conj eq_refl eq_refl)).")
    lines.extend(f"Definition bound_{proof} := {proof} verified." for proof in _PROOFS)
    return ("\n".join(lines) + "\n").encode()


def qualify(root: Path) -> dict[str, object]:
    """Cold-check both closures and specialize one abstract caller proof with the checked exports."""
    fixtures = root / "tools/tests/fixtures"
    frozen = (root / stable_lookup_native.FROZEN).read_bytes()
    driver = stable_lookup_native.driver(fixtures, frozen)
    support = (f"Require Export {elaborate_types.PROOF_PRELUDE}.\n" + elaborate_types._EXTENT_PRELUDE
               + elaborate_types._WORD_REPLAY_PRELUDE + elaborate_types._MIDPOINT_PRELUDE + pair_prelude()).encode()
    caller = (fixtures / "settings_caller_v2.v").read_bytes()
    contract = (fixtures / "settings_api_v2.v").read_bytes()
    units = {
        f"{elaborate_types.PROOF_PRELUDE}.v": rocq_cache.prelude_source(),
        "PairSupport.v": support,
        "LookupAPI.v": contract,
        "settings_caller_v2.v": caller,
        "settings_backing.v": (fixtures / "settings_backing.v").read_bytes(),
    }
    evidence: dict[str, dict[str, object]] = {}
    with tempfile.TemporaryDirectory() as directory:
        workspace = Path(directory) / "packages"
        for package in (Path("core/ranges"), Path("sequences/byte-sequences")):
            shutil.copytree(root / "stdlib" / package, workspace / package.name)
        for client in ("settings/v2", "settings-caller"):
            shutil.copytree(root / "examples/math-packages" / client, workspace / client)
        lock = Path(directory) / "client.lock"
        sort = workspace / "byte-sequences/PairedSort.hf"
        fixed = (workspace / "settings-caller/Resolve.hf").read_bytes()
        trial = stable_lookup_link.Trial(Path(directory), fixtures, driver)
        for variant in ("Left", "Right"):
            if variant == "Right":
                sort.write_bytes(other_network(sort.read_bytes()))
                try:
                    packages.checked_modules(root, workspace, lock)
                except ValueError as stale:
                    if "stale package lock" not in str(stale):
                        raise
                else:
                    raise ValueError("changed network reused a stale lock")
            start = perf_counter_ns()
            packages.lock_package(root, workspace, "settings-caller", "v1", lock)
            nav = Navigation()
            raw, closure, modules = packages.checked_modules(root, workspace, lock, linked_proofs=True, navigation=nav)
            elapsed = perf_counter_ns() - start
            lowered = stable_lookup_native.lower(closure.sources, modules, nav)
            if closure.sources["Client.Resolve"] != fixed:
                raise ValueError("caller changed across providers")
            for name, code in packages.proof_sources(modules).items():
                data = code.encode()
                if units.setdefault(name, data) != data:
                    raise ValueError(f"conflicting proof unit {name}")
            binding = _binding(modules)
            units[f"{variant}.v"] = binding
            evidence[variant] = {
                "lock_sha256": sha256_bytes(raw),
                "instance": closure.scopes["Settings.Lookup"].instance,
                "sort_sha256": sha256_bytes(closure.sources["Sequences.PairedSort"]),
                "provider_proofs": {name: sha256_bytes(modules[name].gallina.encode())
                                    for name in ("Sequences.PairedSort", "Settings.Lookup", "Sequences.Search")},
                "binding_sha256": sha256_bytes(binding),
                "runtime": stable_lookup_native.replay(fixtures, lowered, driver),
                "link": trial.link(lowered, variant),
                "lock_and_elaborate_ns": elapsed,
            }
            packages.recheck_locked_inputs(root, workspace, lock, raw)
        links = trial.finish()
        for key in ("instance", "sort_sha256", "lock_sha256", "provider_proofs", "binding_sha256"):
            if evidence["Left"][key] == evidence["Right"][key]:
                raise ValueError(f"unchanged {key} across different providers")
        for name, content in units.items():
            # The handwritten caller quantifies over its public API in a Section.
            # Audit the closed specializations below, after supplying every field.
            if name in ("settings_caller_v2.v", "settings_backing.v"):
                solver_ledger.check_kernel_profile(content.decode())
            elif solver_ledger.ledger(content.decode()):
                raise ValueError(f"unexpected assumptions in {name}")
        axioms, compile_ns, check_ns = rocq_cache.verify_gallina_units(
            list(units.items()), audit_imports=("Left", "Right"),
            theorem_refs=tuple(f"{variant}.bound_{proof}" for variant in evidence for proof in _PROOFS),
            module_name="LookupAPI", prefix="holdfast-stable-lookup-", use_cache=False,
        )
        if axioms:
            raise ValueError(f"caller introduced assumptions: {axioms}")
        return {
            "schema": 1, "endpoint": "source-verified", "kernel_assumptions": axioms,
            "caller_sha256": sha256_bytes(fixed), "caller_proof_sha256": sha256_bytes(caller),
            "backing_proof_sha256": sha256_bytes(units["settings_backing.v"]),
            "host_links": links,
            "frozen_cases_sha256": sha256_bytes(frozen),
            "contract_sha256": sha256_bytes(contract), "support_sha256": sha256_bytes(support),
            "providers": evidence, "theorems_per_binding": list(_PROOFS),
            "compile_ns": compile_ns, "rocqchk_ns": check_ns,
        }
