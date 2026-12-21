# SPDX-License-Identifier: Apache-2.0
"""Emit [locked map proofs](../../docs/tooling/map-replay.md) in the dual-checker fragment."""

import re
import shutil
from pathlib import Path
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from toolchain import kernel_verdict, map_binding, minicic_checker, packages, proofenv, rocq_cache
from toolchain.atomic import write_report
from toolchain.elaborate_types import (
    PROOF_PRELUDE,
    PROOF_PRELUDE_IMPORT,
    PROOF_PRELUDE_REQUIRE,
    CheckedElaboration,
)
from toolchain.hashing import file_sha256, sha256_bytes
from toolchain.minicic_core import replay as replay_fragment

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


def _compare_modes(units: dict[str, bytes], result: kernel_verdict.Replay) -> dict[str, int]:
    """Exercise all three paths on identical proof inputs and one false claim."""
    wrong = {**units, "WrongGap": _FALSE_CLAIM}
    expected = minicic_checker.check_gallina_package("WrongGap", wrong)
    if expected.status != "rejected" or not expected.error.startswith("WrongGap: type mismatch"):
        raise ValueError(f"serial checker missed the wrong gap: {expected}")
    timings: dict[str, int] = {}
    for mode, jobs, reference in (("reference", 1, True), ("parallel", 2, False)):
        start = perf_counter_ns()
        verdict = minicic_checker.check_gallina_package("MapClaims", units, jobs=jobs, reference=reference)
        timings[mode + "_ns"] = perf_counter_ns() - start
        if verdict != result.verdict:
            raise ValueError(f"{mode} map replay differs from serial checking: {verdict}")
        if reference and (verdict.arithmetic_hits or verdict.memo_hits):
            raise ValueError("reference replay used a shortcut")
        if jobs > 1:
            if not verdict.parallel_bodies:
                raise ValueError("map replay exercised no parallel bodies")
            timings["parallel_bodies"] = verdict.parallel_bodies
        refusal = minicic_checker.check_gallina_package("WrongGap", wrong, jobs=jobs, reference=reference)
        if refusal != expected:
            raise ValueError(f"{mode} wrong gap diagnosis changed: {refusal}")
    return {**timings, "serial_ns": result.minicic_ns, "memo_hits": result.verdict.memo_hits,
            "arithmetic_hits": result.verdict.arithmetic_hits}


def replay(units: dict[str, bytes]) -> dict[str, object]:
    with TemporaryDirectory() as temp:
        result = kernel_verdict.replay("MapClaims", units, Path(temp))
        if not result.report["accepted"]:
            raise ValueError(f"dual replay refused map proofs: {result.report['error']}")
        _refuse_false_claim(Path(temp), units)
        fragment = replay_fragment(Path(temp), maps=True)
    claims = [d.removeprefix("Definition:MapClaims.") for d in result.declarations
              if d.startswith("Definition:MapClaims.")]
    if set(claims) != set(_CLAIMS):
        raise ValueError("incomplete map or roster claim inventory")
    return {
        "dual_kernel": result.report,
        "digest": result.report["digest_sha256"], "assumptions": result.report["assumptions"],
        "units": result.report["source_sha256"],
        "claims": claims, "generated": [d for d in result.declarations
                                        if d.startswith(("Definition:Provider.", "Definition:Roster."))],
        "checked_declarations": len(result.declarations),
        "minicic_ns": result.minicic_ns, "rocq_and_rocqchk_ns": result.rocq_and_rocqchk_ns,
        "wrong_gap_refused": ["minicic", "rocq"],
        "verified_fragment": fragment,
        "checker_modes": _compare_modes(units, result),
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
            sidecar = destination / "dual-kernel.json"
            write_report(sidecar, report["dual_kernel"])
            (destination / "WrongGap.v").write_bytes(_FALSE_CLAIM)
            (destination / packages.MANIFEST).write_bytes((caller.parent / packages.MANIFEST).read_bytes())
            for unit, data in units.items():
                (destination / f"{unit}.v").write_bytes(data)
            reports[version] = {
                **report, "lock_sha256": sha256_bytes(raw), "translation": binding,
                "dual_kernel_sha256": file_sha256(sidecar),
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
