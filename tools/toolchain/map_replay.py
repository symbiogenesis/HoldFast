# SPDX-License-Identifier: Apache-2.0
"""Emit [locked map proofs](../../docs/tooling/map-replay.md) in the dual-checker fragment."""

import re
import shutil
from pathlib import Path
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from toolchain import map_binding, minicic_checker, packages, proofenv, rocq_cache
from toolchain.atomic import write_report
from toolchain.elaborate_types import (
    PROOF_PRELUDE,
    PROOF_PRELUDE_IMPORT,
    PROOF_PRELUDE_REQUIRE,
    CheckedElaboration,
)
from toolchain.hashing import file_sha256, sha256_bytes

_PROVIDER = "Math.Maps"
_CLIENT = "Roster.Shifts"
_UNITS = {_PROVIDER: "Provider", _CLIENT: "Roster"}
_CLAIMS = (
    "size_law", "fill_hit", "fill_frame", "set_hit", "set_frame", "match_frame",
    "match_first", "match_gap", "match_second", "match_after", "check_before", "check_start",
)
_PRIMITIVES = {
    "Datatypes.unit": "munit", "Datatypes.tt": "mt",
    "Datatypes.nat": "mnat", "Datatypes.O": "mz", "Datatypes.S": "ms",
    "Datatypes.bool": "mbool", "Datatypes.true": "yes", "Datatypes.false": "no",
    "Datatypes.prod": "mprod", "Datatypes.pair": "mpair",
    "Datatypes.fst": "mfst", "Datatypes.snd": "msnd",
    "Logic.eq": "same", "Logic.eq_refl": "same_refl", "Logic.eq_sym": "same_sym",
    "Logic.eq_trans": "same_trans", "Nat.add": "madd", "Nat.leb": "mleb",
    "Nat.ltb": "mltb", "Nat.eqb": "meqb",
}


def _numeral(match: re.Match[str]) -> str:
    value = int(match[1])
    if value > 64:
        raise ValueError("map replay accepts numerals up to 64")
    return "(ms " * value + "mz" + ")" * value


def _primitive(match: re.Match[str]) -> str:
    if match[1] not in _PRIMITIVES:
        raise ValueError(f"unsupported map primitive {match[1]}")
    return _PRIMITIVES[match[1]]


def _terms(text: str) -> str:
    """Change notation and support names without choosing proofs or computing values."""
    names: dict[str, str] = {}
    text = re.sub(r"\bholdfast_v\d+\b", lambda m: names.setdefault(m[0], f"v{len(names)}"), text)
    text = text.replace("Type@{holdfast_u0}", "Type")
    text = re.sub(r"\((\d+) : Corelib\.Init\.Datatypes\.nat\)", _numeral, text)
    text = re.sub(r"@?Corelib\.Init\.(\w+\.\w+)", _primitive, text)
    text = re.sub(r"@(?=holdfast_|Provider_|Roster_)", "", text)
    # In this fragment the true arm is an explicitly typed variable.
    domains = dict(re.findall(r"\((v\d+) : (v\d+)\)", text))

    def conditional(match: re.Match[str]) -> str:
        if match[2] not in domains or "(if " in match[1]:
            raise ValueError("unsupported conditional in map replay")
        return f"(choose {domains[match[2]]} {match[1]} {match[2]} "

    return re.sub(r"\(if (.+?) then (v\d+) else ", conditional, text)


def _body(checked: CheckedElaboration, modules: dict[str, CheckedElaboration]) -> str:
    """Consume the complete linked module, refusing extra statements or unbound imports."""
    unit = checked.proof_unit
    if unit is None or unit.dependencies != (() if checked.module == _PROVIDER else (_PROVIDER,)):
        raise ValueError(f"unexpected proof dependencies for {checked.module}")
    requires = f"Require Import {PROOF_PRELUDE}.\n" + PROOF_PRELUDE_REQUIRE
    imports = f"Export {PROOF_PRELUDE}.\n" + PROOF_PRELUDE_IMPORT
    for name in unit.dependencies:
        imported = modules[name].proof_unit
        if imported is None:
            raise ValueError(f"missing linked unit for {name}")
        requires += f"Require {imported.name}.\n"
        imports += f"Import {imported.name}.{imported.module}.\n"
    header = requires + f"Module {unit.module}.\n\n" + imports + "\n"
    end = f"\n\nEnd {unit.module}.\n"
    lines = checked.gallina.split("\n", 2)
    if (len(lines) != 3 or not all(re.fullmatch(r"\(\* [^*]+ \*\)", line) for line in lines[:2])
            or not lines[2].startswith(header) or not lines[2].endswith(end)):
        raise ValueError("unsupported linked proof header")
    return lines[2][len(header):-len(end)]


def emit(modules: dict[str, CheckedElaboration]) -> dict[str, bytes]:
    """Preserve every declaration and reference in the linked map and roster outputs."""
    if tuple(modules) != tuple(_UNITS):
        raise ValueError("expected only the locked finite map and shift roster modules")
    units = {"MapKernel": Path(__file__).with_name("MapKernel.v").read_bytes()}
    symbols: dict[str, str] = {}
    for name, checked in modules.items():
        unit = checked.proof_unit
        if unit is None or checked.module != name:
            raise ValueError(f"missing linked module {name}")
        prefix = "holdfast_m" + unit.module.removeprefix("HoldFastPackage_")
        body = _body(checked, modules)
        for chunk in body.split("\n\n"):
            match = re.fullmatch(rf"Definition ({prefix}_d\d+_(\w+)) : .+ :=\n  .+\.", chunk)
            if not match or match[1] in symbols:
                raise ValueError(f"unsupported map declaration: {chunk[:120]}")
            symbols[match[1]] = f"{_UNITS[name]}_{match[2]}"

        def reference(match: re.Match[str]) -> str:
            if match[0] not in symbols:
                raise ValueError(f"unbound map reference {match[0]}")
            return symbols[match[0]]

        rendered = _terms(re.sub(r"\bholdfast_m[a-f0-9]+_\w+", reference, body))
        dependencies = " ".join(["MapKernel", *(_UNITS[d] for d in unit.dependencies)])
        source = f"Require Import {dependencies}.\n\n{rendered}\n".encode()
        units[_UNITS[name]] = source
    for test in ("MapReference", "MapClaims"):
        units[test] = Path(__file__).with_name(f"{test}.v").read_bytes()
    if any(len(source) > 65_536 for source in units.values()):
        raise ValueError("map replay exceeds the independent package limit")
    return units


_FALSE_CLAIM = b"""Require Import MapKernel Provider Roster MapReference MapClaims.
Definition gap_is_morning : same mnat (Provider_Read mnat tuesday twelve) one :=
  Roster_ShiftBoundaries_ensures_1 mt.
"""


def _refuse_false_claim(directory: Path, units: dict[str, bytes]) -> None:
    bad = minicic_checker.check_gallina_package("WrongGap", {**units, "WrongGap": _FALSE_CLAIM})
    if bad.accepted or not bad.error.startswith("WrongGap: type mismatch"):
        raise ValueError(f"expected a wrong gap assignment refusal, got {bad}")
    (directory / "WrongGap.v").write_bytes(_FALSE_CLAIM)
    failed = rocq_cache.compile_minicic_unit([*proofenv.rocq_command(), "-q"], directory, "WrongGap.v")
    if failed.returncode == 0 or "expected to have type" not in failed.stderr:
        raise ValueError(f"expected a Rocq type refusal for the gap assignment, got {failed.stderr}")


def replay(units: dict[str, bytes]) -> dict[str, object]:
    started = perf_counter_ns()
    result = minicic_checker.check_gallina_package("MapClaims", units)
    if not result.accepted or result.assumptions:
        raise ValueError(f"independent checker refused map proofs: {result.error}")
    checked = perf_counter_ns()
    with TemporaryDirectory() as temp:
        sources = [(f"{unit}.v", units[unit]) for unit in result.checked_units]
        rocq_cache.materialize_units(
            Path(temp), sources, compile_fn=rocq_cache.compile_minicic_unit, use_default_cache=False,
        )
        rocq_cache.check_kernel(Path(temp), result.checked_units, use_cache=False)
        audited = perf_counter_ns()
        _refuse_false_claim(Path(temp), units)
    claims = [d.removeprefix("Definition:MapClaims.") for d in result.checked_declarations
              if d.startswith("Definition:MapClaims.")]
    if set(claims) != set(_CLAIMS):
        raise ValueError("incomplete map or roster claim inventory")
    return {
        "digest": result.digest_sha256, "assumptions": list(result.assumptions),
        "units": {unit: sha256_bytes(data) for unit, data in units.items()},
        "claims": claims, "generated": [d for d in result.checked_declarations
                                        if d.startswith(("Definition:Provider.", "Definition:Roster."))],
        "checked_declarations": len(result.checked_declarations),
        "minicic_ns": checked - started, "rocq_and_rocqchk_ns": audited - checked,
        "wrong_gap_refused": ["minicic", "rocq"],
    }


def _upgrade(root: Path, workspace: Path, lock: Path) -> None:
    manifest = workspace / "roster/v1" / packages.MANIFEST
    previous = manifest.read_bytes()
    manifest.write_bytes(previous.replace(b'finite-maps = "v1"', b'finite-maps = "v2"'))
    try:
        packages.checked_modules(root, workspace, lock, linked_proofs=True)
    except ValueError as exc:
        if "stale package lock" not in str(exc):
            raise
    else:
        raise ValueError("roster still builds with a stale provider lock")


def qualify(root: Path, output: Path | None = None) -> dict[str, object]:
    """Rebuild the private representation and recheck the retained client without search."""
    if output is not None and output.exists():
        raise ValueError("map replay requires a new output directory")
    with TemporaryDirectory() as temp:
        workspace = Path(temp) / "packages"
        for name in ("finite-maps", "roster"):
            shutil.copytree(root / "examples/math-packages" / name, workspace / name)
        retained = Path(temp) / "proofs"
        previous: dict[str, bytes] = {}
        reports: dict[str, object] = {}
        caller = workspace / "roster/v1/Shifts.hf"
        original_caller = caller.read_bytes()
        changed: set[str] = set()
        for version in ("v1", "v2"):
            if version == "v2":
                _upgrade(root, workspace, retained / "v1/roster.lock")
            destination = retained / version
            destination.mkdir(parents=True)
            lock = destination / "roster.lock"
            packages.lock_package(root, workspace, "roster", "v1", lock)
            started = perf_counter_ns()
            raw, closure, linked = packages.checked_modules(root, workspace, lock, linked_proofs=True)
            units = emit(linked)
            elaborated = perf_counter_ns()
            if closure.sources[_CLIENT] != original_caller:
                raise ValueError("roster source changed across the provider upgrade")
            if previous:
                changed = {name for name in units.keys() | previous.keys() if previous.get(name) != units.get(name)}
                if changed != {"Provider"}:
                    raise ValueError(f"expected only the map representation to change, got {changed}")
                units["Roster"] = previous["Roster"]
                if not all(b"Definition Provider_" + decl + b" :" in units["Provider"] for decl in (
                    b"SlotIndex", b"SlotIndex_ensures_1", b"EntryIndex",
                )):
                    raise ValueError("missing shifted slot representation proofs")
            applied = units["Roster"].count(b"Provider_ReadOutside")
            handwritten = units["MapReference"].count(b"Provider_ReadOutside")
            if applied != 2 or handwritten != 2:
                raise ValueError("expected two applications of the public frame law in each client")
            binding = map_binding.verify(closure.sources, linked, units)
            report = replay(units)
            packages.recheck_locked_inputs(root, workspace, lock, raw)
            (destination / "WrongGap.v").write_bytes(_FALSE_CLAIM)
            (destination / packages.MANIFEST).write_bytes((caller.parent / packages.MANIFEST).read_bytes())
            for unit, data in units.items():
                (destination / f"{unit}.v").write_bytes(data)
            reports[version] = {
                **report, "lock_sha256": sha256_bytes(raw), "translation": binding,
                "source_sha256": {name: sha256_bytes(data) for name, data in closure.sources.items()},
                "linked_gallina_sha256": {name: sha256_bytes(m.gallina.encode()) for name, m in linked.items()},
                "elaboration_and_emission_ns": elaborated - started,
                "frame_uses": {"generated": applied, "handwritten": handwritten},
            }
            previous = units
        result: dict[str, object] = {
            "accepted": True, "versions": reports, "stale_lock_refused": True,
            "changed_units": sorted(changed), "caller_proof_edits": {
                "generated": int("Roster" in changed), "handwritten": int("MapReference" in changed),
            },
            "producer_sha256": file_sha256(Path(__file__)),
            "translation_checker_sha256": file_sha256(Path(map_binding.__file__)),
            "minicic_sha256": file_sha256(Path(minicic_checker.__file__)),
        }
        if output is not None:
            write_report(retained / "report.json", result)
            shutil.copytree(retained, output)
        return result
