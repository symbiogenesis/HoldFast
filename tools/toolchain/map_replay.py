# SPDX-License-Identifier: Apache-2.0
"""Emit [locked map proofs](../../docs/tooling/map-replay.md) in the dual-checker fragment."""

import re
import shutil
import subprocess
from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from toolchain import (
    kernel_verdict,
    map_binding,
    minicic_checker,
    minicic_trial,
    packages,
    proofenv,
    rocq_cache,
)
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


def _require_refusal(directory: Path, units: dict[str, bytes], root: str,
                     independent: str, rocq: str, *, line: int | None = None,
                     folds: list[minicic_checker.ArithmeticFold] | None = None) -> minicic_checker.MiniCicVerdict:
    """Run both checkers independently. A timeout or an unrelated failure supplies no refusal."""
    bad = minicic_checker.check_gallina_package(root, units, folds=folds)
    if bad.status != "rejected" or not bad.error.startswith(f"{root}: {independent}"):
        raise ValueError(f"expected {root} refusal for {independent}, got {bad}")
    filename = f"{root}.v"
    (directory / filename).write_bytes(units[root])
    try:
        failed = rocq_cache.compile_minicic_unit([*proofenv.rocq_command(), "-q"], directory, filename)
    except (subprocess.TimeoutExpired, TimeoutError) as exc:
        raise ValueError(f"Rocq timed out checking {filename}") from exc
    diagnostic = " ".join(failed.stderr.split())
    if (failed.returncode != 1 or rocq not in diagnostic
            or (line is not None and not diagnostic.startswith(f'File "./{filename}", line {line},'))):
        raise ValueError(f"expected Rocq refusal for {rocq}, got exit {failed.returncode}: {failed.stderr}")
    return bad


def _compare_modes(
    units: dict[str, bytes], result: kernel_verdict.Replay, expected: minicic_checker.MiniCicVerdict,
) -> dict[str, int]:
    """Exercise all checking modes on identical proof inputs and one false claim."""
    wrong = {**units, "WrongGap": _FALSE_CLAIM}
    timings: dict[str, int] = {}
    for mode, jobs, reference in (("reference", 1, True), ("parallel", 2, False), ("shadow", 1, False)):
        start = perf_counter_ns()
        shadow = mode == "shadow"
        verdict = minicic_checker.check_gallina_package("MapClaims", units, jobs=jobs, reference=reference, shadow=shadow)
        timings[mode + "_ns"] = perf_counter_ns() - start
        if verdict != result.verdict:
            raise ValueError(f"{mode} map replay differs from serial checking: {verdict}")
        if reference and (verdict.arithmetic_hits or verdict.memo_hits or verdict.work.beta_fusions):
            raise ValueError("reference replay used a shortcut")
        if shadow:
            if not verdict.arithmetic_hits or not verdict.memo_hits or not verdict.work.beta_fusions:
                raise ValueError("shadow replay missed an optimization")
            timings.update(shadow_memo_hits=verdict.memo_hits, shadow_arithmetic_hits=verdict.arithmetic_hits,
                           shadow_beta_fusions=verdict.work.beta_fusions)
        refusal = minicic_checker.check_gallina_package("WrongGap", wrong, jobs=jobs, reference=reference, shadow=shadow)
        if refusal != expected:
            raise ValueError(f"{mode} wrong gap diagnosis changed: {refusal}")
        if jobs > 1:
            for label, parallel, serial in (("", verdict, result.verdict), ("wrong_gap_", refusal, expected)):
                if not 0 < parallel.parallel_prefixes < parallel.parallel_bodies:
                    raise ValueError("map replay did not share checked prefixes between bodies")
                if (parallel.work != serial.work or parallel.memo_hits != serial.memo_hits
                        or parallel.arithmetic_hits != serial.arithmetic_hits):
                    raise ValueError("parallel map replay changed the work through the first refusal")
                timings[label + "parallel_bodies"] = parallel.parallel_bodies
                timings[label + "parallel_prefixes"] = parallel.parallel_prefixes
    return {**timings, "serial_ns": result.minicic_ns, "memo_hits": result.verdict.memo_hits,
            "arithmetic_hits": result.verdict.arithmetic_hits, "wrong_gap_arithmetic_hits": expected.arithmetic_hits,
            "beta_fusions": result.verdict.work.beta_fusions}


def replay(units: dict[str, bytes], *, measure_version: str | None = None) -> dict[str, object]:
    with TemporaryDirectory() as temp:
        accepted: list[minicic_checker.ArithmeticFold] = []
        rejected: list[minicic_checker.ArithmeticFold] = []
        result = kernel_verdict.replay("MapClaims", units, Path(temp), folds=accepted)
        if not result.report["accepted"]:
            raise ValueError(f"dual replay refused map proofs: {result.report['error']}")
        wrong_gap = _require_refusal(Path(temp), {**units, "WrongGap": _FALSE_CLAIM}, "WrongGap",
                                    "type mismatch", "expected to have type", folds=rejected)
        if (len(accepted) != result.verdict.arithmetic_hits or len(rejected) != wrong_gap.arithmetic_hits
                or not accepted or not any(row.owner.startswith("WrongGap.") for row in rejected)):
            raise ValueError("incomplete map arithmetic transcript")
        fragment = replay_fragment(Path(temp), maps=True, accepted=accepted, rejected=rejected)
    claims = [d.removeprefix("Definition:MapClaims.") for d in result.declarations
              if d.startswith("Definition:MapClaims.")]
    if set(claims) != set(_CLAIMS):
        raise ValueError("incomplete map or roster claim inventory")
    report: dict[str, object] = {
        "dual_kernel": result.report,
        "digest": result.report["digest_sha256"], "assumptions": result.report["assumptions"],
        "units": result.report["source_sha256"],
        "claims": claims, "generated": [d for d in result.declarations
                                        if d.startswith(("Definition:Provider.", "Definition:Roster."))],
        "checked_declarations": len(result.declarations),
        "minicic_ns": result.minicic_ns, "rocq_and_rocqchk_ns": result.rocq_and_rocqchk_ns,
        "wrong_gap_refused": ["minicic", "rocq"],
        "wrong_gap_minicic_status": wrong_gap.status,
        "verified_fragment": fragment,
        "checker_modes": _compare_modes(units, result, wrong_gap),
    }
    if measure_version is not None:
        report["profile"] = minicic_trial.profile(
            measure_version, units, {**units, "WrongGap": _FALSE_CLAIM}, result.verdict, wrong_gap,
        )
    return report


def _swapped_limits(provider: CheckedElaboration) -> CheckedElaboration:
    """Keep the proof untouched and exchange two Nat arguments in the size law's conclusion."""
    altered, count = re.subn(
        r"(_SizePreserved : .*?_Fill holdfast_v\d+ holdfast_v\d+ )"
        r"(holdfast_v\d+) (holdfast_v\d+)(?= holdfast_v\d+\))",
        r"\1\3 \2", provider.gallina,
    )
    if count != 1:
        raise ValueError("expected one size law application to mutate")
    return replace(provider, gallina=altered)


def _require_mismatch(closure: packages.Closure, name: str, modules: dict[str, CheckedElaboration],
                      candidate: dict[str, bytes], expected: str) -> None:
    try:
        map_binding.verify(closure, modules, candidate)
    except ValueError as exc:
        if str(exc) != expected:
            raise ValueError(f"{name} failed at the wrong check: {exc}") from exc
    else:
        raise ValueError(f"map translation accepted mutation {name}")


def _hour_substitutions(closure: packages.Closure, linked: dict[str, CheckedElaboration],
                        units: dict[str, bytes], prefix: Path) -> dict[str, object]:
    """Move the last observation to every other hour while preserving the exact proof."""
    client = linked[_CLIENT]
    earlier, declaration, last = client.gallina.rpartition("Definition ")
    signature, assignment, proof = last.partition(":=\n")
    literal = "(17 : Corelib.Init.Datatypes.nat)"
    if not assignment or "_ShiftBoundaries_ensures_3 : " not in signature or signature.count(literal) != 1:
        raise ValueError("expected the final Tuesday observation at hour 17")
    original_proof = units["Roster"].rpartition(b":=\n")[2]
    refusal = "Roster_ShiftBoundaries_ensures_3 differs from its source boundary"
    cases: list[dict[str, object]] = []
    for hour in range(24):
        if hour == 17:
            continue
        moved = signature.replace(literal, f"({hour} : Corelib.Init.Datatypes.nat)")
        gallina = earlier + declaration + moved + assignment + proof
        modules = {**linked, _CLIENT: replace(client, gallina=gallina)}
        candidate = emit(modules)
        if ({name for name in units if units[name] != candidate[name]} != {"Roster"}
                or candidate["Roster"].rpartition(b":=\n")[2] != original_proof):
            raise ValueError(f"hour {hour} must change the roster statement and keep the proof")
        _require_mismatch(closure, f"hour {hour}", modules, candidate, refusal)
        inputs = {name: candidate[name] for name in ("MapKernel", "Provider", "Roster")}
        hashes = {name: sha256_bytes(data) for name, data in inputs.items()}
        digest = minicic_checker.package_digest(tuple(inputs), hashes)
        directory = shutil.copytree(prefix, prefix.parent / f"hour-{hour}")
        row: dict[str, object] = {
            "hour": hour, "linked_roster_sha256": sha256_bytes(gallina.encode()),
            "roster_sha256": hashes["Roster"], "input_sha256": digest,
        }
        # The original proof establishes a zero assignment. Both occupied shifts contradict it.
        if 8 <= hour < 12 or 13 <= hour < 17:
            line = inputs["Roster"].rpartition(b":=\n")[0].count(b"\n") + 2
            reason = "while it is expected to have type"
            verdict = _require_refusal(directory, inputs, "Roster", "type mismatch", reason, line=line)
            row.update(rocq_status="rejected", rocqchk_status="not_run", rocq_reason=reason, line=line)
        else:
            verdict = minicic_checker.check_gallina_package("Roster", inputs)
            if not verdict.accepted or verdict.assumptions or verdict.digest_sha256 != digest:
                raise ValueError(f"expected conversion to zero at hour {hour}, got {verdict}")
            rocq_cache.materialize_units(directory, [("Roster.v", inputs["Roster"])],
                                        compile_fn=rocq_cache.compile_minicic_unit, use_default_cache=False)
            assumptions = rocq_cache.check_kernel(directory, tuple(inputs), timeout=180, use_cache=False)
            if assumptions != []:
                raise ValueError(f"Rocq reported assumptions at hour {hour}: {assumptions}")
            row.update(rocq_status="accepted", rocqchk_status="accepted", assumptions=assumptions)
        if any(file_sha256(directory / f"{name}.v") != digest for name, digest in hashes.items()):
            raise ValueError(f"Rocq input changed for hour {hour}")
        row["minicic_status"] = verdict.status
        cases.append(row)
    return {
        "original_hour": 17, "proof_sha256": sha256_bytes(original_proof), "refusal": refusal,
        "translation_refused": len(cases), "cases": cases,
        **{f"{kernel}_{status}": sum(case[f"{kernel}_status"] == status for case in cases)
           for kernel in ("minicic", "rocq") for status in ("accepted", "rejected")},
    }


def _mutations(closure: packages.Closure, linked: dict[str, CheckedElaboration],
               units: dict[str, bytes]) -> tuple[dict[str, object], dict[str, object]]:
    """Challenge the source check with convertible claims, broken exports and stale metadata."""
    results: dict[str, object] = {}

    def convertible(name: str, modules: dict[str, CheckedElaboration], unit: str,
                    candidate: dict[str, bytes], expected: str) -> None:
        if {key for key in units if units[key] != candidate[key]} != {unit}:
            raise ValueError(f"{name} must change only {unit}")
        _require_mismatch(closure, name, modules, candidate, expected)
        with TemporaryDirectory() as temp:
            verdict = kernel_verdict.replay("MapClaims", candidate, Path(temp)).report
        if not verdict["accepted"]:
            raise ValueError(f"expected both kernels to accept {name}: {verdict['error']}")
        results[name] = {
            "refusal": expected, "unit": unit, "unit_sha256": sha256_bytes(candidate[unit]),
            "digest_sha256": verdict["digest_sha256"],
            "minicic_status": verdict["minicic_status"], "rocq_status": verdict["rocq_status"],
        }

    swapped = {**linked, _PROVIDER: _swapped_limits(linked[_PROVIDER])}
    convertible("swapped_limits", swapped, "Provider", emit(swapped),
                "Provider_SizePreserved differs from its source binders")
    client = linked[_CLIENT]
    before, declaration, last = client.gallina.rpartition("Definition ")
    shifted = last.replace("(17 : Corelib.Init.Datatypes.nat)", "(18 : Corelib.Init.Datatypes.nat)")
    moved = {**linked, _CLIENT: replace(client, gallina=before + declaration + shifted)}
    convertible("moved_boundary", moved, "Roster", emit(moved),
                "Roster_ShiftBoundaries_ensures_3 differs from its source boundary")
    claims = units["MapClaims"].replace(b"Roster_ShiftBoundaries_ensures_1 mt.",
                                       b"Roster_ShiftBoundaries_ensures_3 mt.", 1)
    convertible("misbound_gap", linked, "MapClaims", {**units, "MapClaims": claims},
                "changed map replay input MapClaims")

    proof = client.proof_unit
    if proof is None:
        raise ValueError("missing linked roster proof")
    stale = replace(client, proof_unit=replace(proof, dependencies=("Math.Absent",)))
    changed = replace(client, gallina=client.gallina.replace("Require HoldFastUnit_", "Require Absent_", 1))
    for name, altered, reason in (
        ("stale_dependency", stale, "changed proof unit or dependencies in Roster.Shifts"),
        ("changed_require", changed, "changed linked map header in Roster.Shifts"),
    ):
        _require_mismatch(closure, name, {**linked, _CLIENT: altered}, units, reason)
        results[name] = {"refusal": reason, "minicic_status": "not_run", "rocq_status": "not_run"}

    # A fresh prefix prevents rejected units from contaminating the accepted package.
    prefix = {name: units[name] for name in ("MapKernel", "Provider")}
    with TemporaryDirectory() as temp:
        compiled = Path(temp) / "prefix"
        compiled.mkdir()
        rocq_cache.materialize_units(compiled, [(f"{name}.v", data) for name, data in prefix.items()],
                                    compile_fn=rocq_cache.compile_minicic_unit, use_default_cache=False)
        for name, old, new, reason, independent, rocq in (
            ("wrong_domain", b"(v1 : mnat)", b"(v1 : mbool)", "map translation changed Roster_AssignDay signature",
             "type mismatch", 'Found type "mnat" where "mbool" was expected'),
            ("missing_import", b"MapKernel Provider.", b"MapKernel MissingProvider.", "changed imports in Roster",
             "missing Gallina unit 'MissingProvider'", "Unable to locate library MissingProvider"),
        ):
            roster = units["Roster"].replace(old, new, 1)
            _require_mismatch(closure, name, linked, {**units, "Roster": roster}, reason)
            directory = shutil.copytree(compiled, Path(temp) / name)
            _require_refusal(directory, {**prefix, "Roster": roster}, "Roster", independent, rocq)
            results[name] = {
                "refusal": reason, "unit": "Roster", "unit_sha256": sha256_bytes(roster),
                "minicic_status": "rejected", "rocq_status": "rejected",
                "minicic_reason": independent, "rocq_reason": rocq,
            }
        substitutions = _hour_substitutions(closure, linked, units, compiled)
    return results, substitutions


def _upgrade(root: Path, workspace: Path, lock: Path) -> None:
    manifest = workspace / "roster" / packages.MANIFEST
    previous = manifest.read_bytes()
    manifest.write_bytes(previous.replace(b'finite-maps = "v1"', b'finite-maps = "v2"'))
    try:
        packages.checked_modules(root, workspace, lock, linked_proofs=True)
    except ValueError as exc:
        if "stale package lock" not in str(exc):
            raise
    else:
        raise ValueError("roster still builds with a stale provider lock")


def qualify(root: Path, output: Path | None = None, *, measure: bool = False) -> dict[str, object]:
    """Rebuild the private representation and recheck the retained client without search."""
    if output is not None and output.exists():
        raise ValueError("map replay requires a new output directory")
    with TemporaryDirectory() as temp:
        workspace = Path(temp) / "packages"
        shutil.copytree(root / "stdlib/math/finite-maps", workspace / "finite-maps")
        shutil.copytree(root / "examples/library-clients/roster", workspace / "roster")
        retained = Path(temp) / "proofs"
        previous: dict[str, bytes] = {}
        reports: dict[str, object] = {}
        caller = workspace / "roster/Shifts.hf"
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
            binding = map_binding.verify(closure, linked, units)
            report = replay(units, measure_version=version if measure else None)
            mutations, substitutions = _mutations(closure, linked, units)
            packages.recheck_locked_inputs(root, workspace, lock, raw)
            sidecar = destination / "dual-kernel.json"
            write_report(sidecar, report["dual_kernel"])
            (destination / "WrongGap.v").write_bytes(_FALSE_CLAIM)
            (destination / packages.MANIFEST).write_bytes((caller.parent / packages.MANIFEST).read_bytes())
            for unit, data in units.items():
                (destination / f"{unit}.v").write_bytes(data)
            reports[version] = {
                **report, "lock_sha256": sha256_bytes(raw), "translation": binding, "mutations": mutations,
                "hour_substitutions": substitutions,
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
            "minicic_sha256": kernel_verdict.minicic_digest(),
        }
        if measure:
            result["measurement"] = minicic_trial.controls()
        if output is not None:
            write_report(retained / "report.json", result)
            shutil.copytree(retained, output)
        return result
