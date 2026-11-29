# SPDX-License-Identifier: Apache-2.0
"""Independent consumers of locked mathematical package builds."""

import hashlib
import json
import re
import shutil
import subprocess
import tempfile
import time
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure
from toolchain import (
    graded_combinators,
    graded_inference,
    graded_synthesis,
    parser,
    proofenv,
    rocq_cache,
    solver_ledger,
)
from toolchain.cli import holdfast_parser

INDEPENDENT_CASES = True


def _command(*args: str | Path, refusal: str | None = None) -> None:
    output = StringIO()
    errors = StringIO()
    with redirect_stdout(output), redirect_stderr(errors):
        status = holdfast_parser.main([str(arg) for arg in args])
    if refusal is None:
        ensure(status == 0, f"{args[0]} failed: {errors.getvalue()}")
    else:
        ensure(status != 0 and refusal in errors.getvalue(),
               f"{args[0]} returned {status}, expected {refusal!r}: {errors.getvalue()}")


def _workspace(directory: Path) -> Path:
    workspace = directory / "package sources"
    shutil.copytree(TOOLS.parent / "examples" / "packages", workspace)
    return workspace


def _lock(workspace: Path) -> Path:
    lock = workspace.parent / "lock.json"
    _command("lock-package", workspace, "scale", "v1", "--output", lock)
    return lock


def _replay(directory: Path, modules: dict[str, str], *, batch: rocq_cache.BatchChecker | None = None) -> None:
    # The expected values come from the client's scale contract.
    gallina = modules["Scale.Calibration"]
    [subject] = re.findall(r"^Module (HoldFastPackage_[a-z0-9_]+)\.$", gallina, re.MULTILINE)
    readings = re.compile(r"^Definition (\w+_ReadScale)\b", re.MULTILINE)
    [operation] = set(readings.findall(gallina)) - set(readings.findall(modules["Weights.Measure"]))
    checks = "".join(
        f"Example reading_{units} : {subject}.{operation} {units} = {value} := eq_refl.\n"
        for units, value in ((0, 2), (7, 9))
    )
    libraries = {"Consumer": gallina + checks, "Provider": modules["Weights.Measure"]}
    target_dir = batch.work_dir if batch is not None else directory
    checked: list[str] = []
    compiler = [*proofenv.rocq_command(), "-q"]
    for base_name, unit in libraries.items():
        name = batch.unique_stem(base_name) if batch is not None else base_name
        path = target_dir / f"{name}.v"
        unit_text, used_prelude = rocq_cache.use_cached_prelude(unit, target_dir, compiler=compiler)
        if used_prelude:
            if batch is not None:
                batch.register("HoldFastPrelude")
            elif "HoldFastPrelude" not in checked:
                checked.append("HoldFastPrelude")
        path.write_text(unit_text, encoding="utf-8", newline="\n")
        _kernel(target_dir, [*compiler, path.name])
        if batch is not None:
            batch.register(name)
        else:
            checked.append(name)
    if batch is None:
        rocq_cache.check_kernel(target_dir, checked)


def _kernel(directory: Path, arguments: list[str]) -> str:
    process = subprocess.run(arguments, cwd=directory, check=False, capture_output=True, timeout=180)
    ensure(process.returncode == 0, f"{arguments}: {(process.stdout + process.stderr)[-3000:]!r}")
    return process.stdout.decode()


def _upgrade(workspace: Path, old: str, new: str, source: str) -> None:
    previous = workspace / "weights" / old
    current = workspace / "weights" / new
    shutil.copytree(previous, current)
    manifest = current / "holdfast-package.toml"
    manifest.write_text(manifest.read_text().replace(f'revision = "{old}"', f'revision = "{new}"'))
    (current / "Measure.hf").write_text(source)
    root = workspace / "scale" / "v1" / "holdfast-package.toml"
    root.write_text(root.read_text().replace(f'weights = "{old}"', f'weights = "{new}"'))


def _client_upgrade() -> None:
    with tempfile.TemporaryDirectory() as temporary:
        directory = Path(temporary)
        workspace = _workspace(directory)
        bundle = directory / "bundle.json"
        lock = _lock(workspace)
        with parser.cached_build(TOOLS.parent) as compiled, compiled.executable.open("rb") as binary:
            first_line = binary.readline(4096)
            ensure(first_line.startswith(b"#!/") and first_line.endswith(b"\n"), "unsupported native parser executable")
            actual = hashlib.sha256(Path(first_line[2:-1].decode()).read_bytes()).hexdigest()
        ensure(json.loads(lock.read_bytes())["producer"]["ocamlrun_sha256"] == actual,
               "package lock differs from the interpreter selected by the parser's shebang")
        _command("build-package", workspace, lock, "--output", bundle)
        before = bundle.read_bytes()
        modules = json.loads(before)["modules"]
        ensure(set(modules) == {"Scale.Calibration", "Weights.Measure"}, "wrong package closure")
        batch = rocq_cache.BatchChecker(prefix="holdfast-locked-upgrade-")
        try:
            _replay(directory, modules, batch=batch)
            library_lock = directory / "weights.lock"
            library_bundle = directory / "weights.json"
            _command("lock-package", workspace, "weights", "v1", "--output", library_lock)
            _command("build-package", workspace, library_lock, "--output", library_bundle)
            ensure(json.loads(library_bundle.read_bytes())["modules"] == {"Weights.Measure": modules["Weights.Measure"]},
                   "standalone library and importing client built different provider outputs")
            _command("build-package", workspace, lock, "--output", bundle)
            ensure(bundle.read_bytes() == before, "rebuilding the same lock changed the bundle")

            source = (workspace / "weights" / "v1" / "Measure.hf").read_text()
            upgraded_source = source.replace("value.Units + 2", "2 + value.Units")
            _upgrade(workspace, "v1", "v2", upgraded_source)
            _command("build-package", workspace, _lock(workspace), "--output", bundle)
            accepted = bundle.read_bytes()
            upgraded = json.loads(accepted)["modules"]
            def weight_type(outputs: dict[str, str]) -> str:
                provider = outputs["Weights.Measure"]
                [definition] = re.finditer(r"^Definition (\w+_Weight) :", provider, re.MULTILINE)
                return provider[definition.start(1):definition.end(1)]

            ensure(weight_type(upgraded) != weight_type(modules), "revisions shared a record identity")
            _replay(directory, upgraded, batch=batch)
            batch.verify_all()
        finally:
            batch.close()

        _upgrade(workspace, "v2", "v3", upgraded_source.replace("Nat units", "Nat quantity").replace("Weight(units)", "Weight(quantity)"))
        _command("build-package", workspace, _lock(workspace), "--output", bundle,
                 refusal="expected argument label 'quantity', got 'units'")
        ensure(bundle.read_bytes() == accepted, "broken external label replaced accepted output")


def _closure_coherence() -> None:
    with tempfile.TemporaryDirectory() as temporary:
        workspace = _workspace(Path(temporary))
        provider = workspace / "weights" / "v1"
        manifest = provider / "holdfast-package.toml"
        manifest.write_text(manifest.read_text().replace("[dependencies]", """
"Weights.First" = "First.hf"
"Weights.Second" = "Second.hf"

[dependencies]"""))
        for name, target, result in (("First", "bool", 5), ("Second", "Nat", 11)):
            (provider / f"{name}.hf").write_text(f"""module Weights.{name};
import Weights.Measure;
public impl {target} : Measure.IMeasured {{ public definition Nat Measure({target} value) => {result}; }}
""")
        client = workspace / "scale" / "v1" / "Calibration.hf"
        original = client.read_text()
        bundle = workspace.parent / "bundle.json"
        imports = ["import Weights.First;", "import Weights.Second;"]
        batch = rocq_cache.BatchChecker(prefix="holdfast-locked-coherence-")
        try:
            for order in (imports, imports[::-1]):
                client.write_text(original.replace("import Weights.Measure;",
                                                   "import Weights.Measure;\n" + "\n".join(order)) + """
public lemma ImportedReadings()
    ensures bool.Measure(true) == 5
    ensures Nat.Measure(7) == 11
    proof { assert bool.Measure(true) == 5; assert Nat.Measure(7) == 11; }
""")
                _command("fmt", client, "--syntax-only")
                _command("build-package", workspace, _lock(workspace), "--output", bundle)
                _replay(workspace.parent, json.loads(bundle.read_bytes())["modules"], batch=batch)
            batch.verify_all()
        finally:
            batch.close()
        client.write_text(original)
        sibling = provider / "Second.hf"
        sibling.write_text(sibling.read_text().replace("public impl Nat : Measure.IMeasured", "public impl bool : Measure.IMeasured")
                           .replace("Measure(Nat value)", "Measure(bool value)"))
        _command("build-package", workspace, _lock(workspace), refusal="overlapping")
        sibling.write_text("module Weights.Second;")
        client.write_text(original + """
public record LocalWeight(Nat Units);
public impl LocalWeight : Measure.IMeasured { public definition Nat Measure(LocalWeight x) => x.Units; }
""")
        _command("fmt", client, "--syntax-only")
        _command("build-package", workspace, _lock(workspace), "--output", bundle)
        client.write_text(original + """
public impl Nat : Measure.IMeasured { public definition Nat Measure(Nat value) => value; }
""")
        _command("fmt", client, "--syntax-only")
        _command("build-package", workspace, _lock(workspace), refusal="must own")


def _namespace_edition() -> None:
    with tempfile.TemporaryDirectory() as temporary:
        directory = Path(temporary)
        workspace = _workspace(directory)
        app = workspace / "scale" / "v1"
        client = app / "Calibration.hf"
        bare = client.read_text().replace("Measure.Weight.Measure(Measure.Make(", "Weight.Measure(Make(")
        client.write_text(bare)
        _command("fmt", client, "--syntax-only")
        _command("build-package", workspace, _lock(workspace), refusal="Weight")
        client.write_text(bare.replace("Weight.Measure(Make(", "Measure.Weight.Measure(Measure.Make("))
        provider = workspace / "weights" / "v1" / "Measure.hf"
        provider.write_text(provider.read_text() + "\npublic definition Nat ReadScale(Nat x) => 9;\n")
        _command("fmt", client, "--syntax-only")
        bundle = directory / "qualified.json"
        _command("build-package", workspace, _lock(workspace), "--output", bundle)
        _replay(directory, json.loads(bundle.read_bytes())["modules"])


def _opaque_provider_upgrade() -> None:
    with tempfile.TemporaryDirectory() as temporary:
        directory = Path(temporary)
        workspace = _workspace(directory)
        provider = workspace / "weights" / "v1" / "Measure.hf"
        source = provider.read_text() + """
private definition Nat Chosen() => 3;
public Nat Capacity() ensures result >= 1 => Chosen();
"""
        provider.write_text(source)
        client = workspace / "scale" / "v1" / "Calibration.hf"
        client.write_text(client.read_text() + """
public lemma PublishedLowerBound()
    ensures (Measure.Capacity() >= 1) == true
    proof { assert (Measure.Capacity() >= 1) == true; }
""")
        _command("fmt", client, "--syntax-only")
        bundle = directory / "bundle.json"
        batch = rocq_cache.BatchChecker(prefix="holdfast-locked-opaque-")
        try:
            _command("build-package", workspace, _lock(workspace), "--output", bundle)
            _replay(directory, json.loads(bundle.read_bytes())["modules"], batch=batch)

            changed = source.replace("private definition Nat Chosen() => 3;", """
private record Limit(Nat Available);
private definition Nat Chosen() => Limit(4).Available;""")
            _upgrade(workspace, "v1", "v2", changed)
            _command("build-package", workspace, _lock(workspace), "--output", bundle)
            accepted = bundle.read_bytes()
            _replay(directory, json.loads(accepted)["modules"], batch=batch)
            batch.verify_all()
        finally:
            batch.close()

        _upgrade(workspace, "v2", "v3", changed.replace(" ensures result >= 1", ""))
        _command("build-package", workspace, _lock(workspace), "--output", bundle,
                 refusal="module 'Scale.Calibration': assertion could not be established")
        ensure(bundle.read_bytes() == accepted, "missing public bound replaced the accepted client")


def _composed_preconditions() -> None:
    with tempfile.TemporaryDirectory() as temporary:
        directory = Path(temporary)
        workspace = _workspace(directory)
        provider = workspace / "weights" / "v1" / "Measure.hf"
        source = provider.read_text() + """
public Nat Seed() ensures result >= 1 => 3;
public Nat Keep(Nat n) requires n >= 1 ensures result >= 1 => n;
public Fn(Nat) -> Nat MakeReader(Nat seed)
    requires seed >= 1 ensures result(7) >= 1 => arg => 6;
"""
        provider.write_text(source)
        client = workspace / "scale" / "v1" / "Calibration.hf"
        original = client.read_text()
        returned_reader_bound = """
public lemma ReturnedReaderBound()
    ensures (Measure.MakeReader(Measure.Seed())(7) >= 1) == true
    proof { assert (Measure.MakeReader(Measure.Seed())(7) >= 1) == true; }
"""
        composed = original + """
public lemma KeptBound()
    ensures (Measure.Keep(Measure.Keep(Measure.Seed())) >= 1) == true
    proof { assert (Measure.Keep(Measure.Keep(Measure.Seed())) >= 1) == true; }
""" + returned_reader_bound
        client.write_text(composed)
        _command("fmt", client, "--syntax-only")
        bundle = directory / "bundle.json"
        _command("build-package", workspace, _lock(workspace), "--output", bundle)
        accepted = bundle.read_bytes()
        gallina = json.loads(accepted)["modules"]["Scale.Calibration"]
        [subject] = re.findall(r"^Module (HoldFastPackage_[a-z0-9_]+)\.$", gallina, re.MULTILINE)
        seed, keep, lemma, reader, reader_bound = (
            re.findall(rf"^Definition (\w+_{name}) :", gallina, re.MULTILINE)[0]
            for name in ("Seed", "Keep", "KeptBound", "MakeReader", "ReturnedReaderBound"))
        check = (f"\nImport {subject}.\nExample observed : Nat.leb 1 ({keep} ({keep} ({seed} tt))) = true "
                 f":= {lemma} tt.\nExample read_seven : Nat.leb 1 ({reader} ({seed} tt) 7) = true "
                 f":= {reader_bound} tt.\nPrint Assumptions observed.\nPrint Assumptions read_seven.\n")
        compiler = [*proofenv.rocq_command(), "-q"]
        unit_text, used_prelude = rocq_cache.use_cached_prelude(gallina + check, directory, compiler=compiler)
        (directory / "Composed.v").write_text(unit_text, encoding="utf-8")
        report = _kernel(directory, [*compiler, "Composed.v"])
        solver_ledger.audit(report, 2, subject, ())
        rocq_cache.check_kernel(directory, ["HoldFastPrelude", "Composed"] if used_prelude else ["Composed"])

        # The producer's precondition would pass if the checker used the returned function's argument as the seed.
        client.write_text(original + returned_reader_bound.replace("Measure.MakeReader(Measure.Seed())", "Measure.MakeReader(0)"))
        _command("fmt", client, "--syntax-only")
        _command("build-package", workspace, _lock(workspace), "--output", bundle,
                 refusal="module 'Scale.Calibration': call precondition")
        ensure(bundle.read_bytes() == accepted, "the unproved producer precondition replaced the checked bundle")

        client.write_text(composed)
        _command("fmt", client, "--syntax-only")
        _upgrade(workspace, "v1", "v2", source.replace("Seed() ensures result >= 1", "Seed()"))
        _command("build-package", workspace, _lock(workspace), "--output", bundle, refusal="precondition")
        ensure(bundle.read_bytes() == accepted, "an unproved inner precondition replaced the checked bundle")


def _calibration_synthesis_trial() -> None:
    """Compare the same locked scale client before and after a zero-point change."""
    nat = graded_combinators.NAT_TYPE
    unary = graded_combinators.ArrowType(graded_inference.GradeLit(1), nat, nat)
    context = (graded_synthesis.ContextVar("units", nat, allowance=1),)
    components = (graded_synthesis.Component("Step", unary, semantics=lambda value: value + 1),)
    budget = graded_synthesis.SynthesisBudget(max_nodes=32, max_depth=4, timeout_ms=2000)
    # Freeze the authored readings and one zero-point revision independently of the search.
    revisions = ((2, 9), (3, 10))

    with tempfile.TemporaryDirectory(prefix="holdfast-calibration-synthesis-") as temporary:
        directory = Path(temporary)
        workspace = _workspace(directory)
        provider = workspace / "weights/v1/Measure.hf"
        client = workspace / "scale/v1/Calibration.hf"
        authored_provider = provider.read_text(encoding="utf-8")
        authored_client = client.read_text(encoding="utf-8")
        original_adapter = "value.Units + 2"
        step = "definition Nat Step(Nat units @ NatExact(1)) => units + 1;"
        ensure(authored_provider.count(original_adapter) == 1, "the authored calibration adapter changed")
        bundle = directory / "bundle.json"
        compiler = [*proofenv.rocq_command(), "-q"]

        def build_and_replay(name: str, offset: int) -> tuple[float, float]:
            started = time.perf_counter()
            _command("build-package", workspace, _lock(workspace), "--output", bundle)
            checked_at = time.perf_counter()
            modules = json.loads(bundle.read_bytes())["modules"]
            gallina = modules["Scale.Calibration"]
            [subject] = re.findall(r"^Module (HoldFastPackage_\w+)\.$", gallina, re.MULTILINE)
            [read_scale] = re.findall(r"^Definition (\w+_ReadScale)\b", gallina, re.MULTILINE)
            proof = f"""
From Stdlib Require Import Lia.
Theorem calibrated_reading : forall units : nat, {subject}.{read_scale} units = units + {offset}.
Proof. intro units. cbv [{subject}.{read_scale}]. cbn. lia. Qed.
Print Assumptions calibrated_reading.
"""
            unit, used_prelude = rocq_cache.use_cached_prelude(gallina + proof, directory, compiler=compiler)
            (directory / f"{name}.v").write_text(unit, encoding="utf-8")
            report = _kernel(directory, [*compiler, f"{name}.v"])
            solver_ledger.audit(report, 1, name, ())
            rocq_cache.check_kernel(directory, ["HoldFastPrelude", name] if used_prelude else [name])
            return checked_at - started, time.perf_counter() - checked_at

        for offset, at_seven in revisions:
            client.write_text(authored_client.replace("ReadScale(0) == 2", f"ReadScale(0) == {offset}")
                              .replace("ReadScale(7) == 9", f"ReadScale(7) == {at_seven}"), encoding="utf-8")
            provider.write_text(authored_provider.replace(original_adapter, f"value.Units + {offset}"),
                                encoding="utf-8")
            baseline_build, baseline_replay = build_and_replay(f"Manual{offset}", offset)

            examples = (((0,), offset), ((7,), at_seven))
            started = time.perf_counter()
            candidate = graded_synthesis.synthesize(nat, context=context, components=components, budget=budget,
                                                    examples=examples)
            search = time.perf_counter() - started
            if not isinstance(candidate, graded_synthesis.SynthesisSuccess):
                raise TypeError(f"calibration candidate search failed: {candidate}")
            ensure(candidate.used_grades == {"units": 1} and candidate.behavioral_rejections >= offset,
                   f"expected shorter, well-typed candidates to fail: {candidate}")
            started = time.perf_counter()
            graded_synthesis.verify_synthesis(candidate)
            synthesis_replay = time.perf_counter() - started
            _, _, declaration = candidate.holdfast_source.split("\n", maxsplit=2)
            generated_definitions = f"{step}\n\n{declaration.removeprefix('public ')}\n"
            provider.write_text(
                authored_provider.replace("public record Weight", f"{generated_definitions}public record Weight")
                .replace(original_adapter, "Synth(value.Units)"), encoding="utf-8",
            )
            started = time.perf_counter()
            _command("fmt", provider, "--syntax-only")
            format_time = time.perf_counter() - started
            generated_build, generated_replay = build_and_replay(f"Generated{offset}", offset)
            print(f"calibration {offset}: nodes={candidate.explored_nodes}, search={search:.6f}s, "
                  f"format={format_time:.3f}s, certificate={synthesis_replay:.3f}s, "
                  f"manual build/replay={baseline_build:.3f}/{baseline_replay:.3f}s, "
                  f"generated build/replay={generated_build:.3f}/{generated_replay:.3f}s")

        accepted = bundle.read_bytes()
        lock = _lock(workspace)
        provider.write_text(provider.read_text(encoding="utf-8").replace("=> units + 1;", "=> units + 2;"),
                            encoding="utf-8")
        _command("build-package", workspace, lock, "--output", bundle, refusal="stale")
        _command("build-package", workspace, _lock(workspace), "--output", bundle,
                 refusal="module 'Scale.Calibration': assertion could not be established")
        ensure(bundle.read_bytes() == accepted, "changed component binding replaced the checked package")

        exhausted = graded_synthesis.synthesize(nat, context=context, components=components,
                                                budget=graded_synthesis.SynthesisBudget(max_nodes=1),
                                                examples=(((0,), 3), ((7,), 10)))
        ensure(isinstance(exhausted, graded_synthesis.SynthesisResidual) and exhausted.status == "exhausted"
               and bool(exhausted.remaining_goals), f"expected an unresolved calibration goal: {exhausted}")
        forbidden = graded_synthesis.synthesize(nat, context=(graded_synthesis.ContextVar("units", nat, allowance=0),),
                                                components=components, budget=budget, examples=(((0,), 3), ((7,), 10)))
        ensure(isinstance(forbidden, graded_synthesis.SynthesisResidual) and forbidden.status == "unsatisfiable",
               f"synthesis consumed the unprovided unit allowance: {forbidden}")
        with patch.object(graded_synthesis, "time") as clock:
            clock.monotonic_ns.side_effect = (0, 2_000_000)
            expired = graded_synthesis.synthesize(nat, context=context, components=components,
                                                  budget=graded_synthesis.SynthesisBudget(timeout_ms=1))
        ensure(isinstance(expired, graded_synthesis.SynthesisResidual) and expired.status == "exhausted"
               and "timeout" in expired.reason and bool(expired.remaining_goals), f"expected deadline refusal: {expired}")


def _telemetry_combinator_trial() -> None:
    """Compare one-shot telemetry envelopes at the same locked source and kernel endpoint."""
    # The outer envelope is consumed once. Both revisions must retain every input
    # counter unmodified at the specified inner grade, with zero proof assumptions.
    revisions = (2, 3)
    minimum_saved_declarations = 1
    source = (TOOLS / "tests/fixtures/graded-telemetry-counter.hf").read_text(encoding="utf-8")
    manual, client = source.split("public definition Box<Nat, 2> RouteCounter", maxsplit=1)
    client = "public definition Box<Nat, 2> RouteCounter" + client

    with tempfile.TemporaryDirectory(prefix="holdfast-telemetry-combinator-") as temporary:
        directory = Path(temporary)
        workspace = directory / "workspace"
        package = workspace / "telemetry/v1"
        package.mkdir(parents=True)
        provider = package / "Counter.hf"
        (package / "holdfast-package.toml").write_text("""# SPDX-License-Identifier: Apache-2.0
name = "telemetry"
revision = "v1"
edition = "math-2"
target = "rocq-gallina"
inputs = []

[modules]
DerivedCombinators = "Counter.hf"

[dependencies]
""", encoding="utf-8")
        lock = directory / "lock.json"
        bundle = directory / "bundle.json"
        compiler = [*proofenv.rocq_command(), "-q"]

        def prepare(provider_source: str, client_source: str) -> float:
            started = time.perf_counter()
            provider.write_text(provider_source + "\n" + client_source, encoding="utf-8")
            _command("fmt", provider, "--syntax-only")
            return time.perf_counter() - started

        def replay(name: str, grade: int, *, wrong_value: bool = False) -> tuple[float, float]:
            started = time.perf_counter()
            _command("lock-package", workspace, "telemetry", "v1", "--output", lock)
            _command("build-package", workspace, lock, "--output", bundle)
            checked_at = time.perf_counter()
            gallina = json.loads(bundle.read_bytes())["modules"]["DerivedCombinators"]
            [namespace] = re.findall(r"^Module (HoldFastPackage_\w+)\.$", gallina, re.MULTILINE)
            prefix = f"holdfast_m{namespace.removeprefix('HoldFastPackage_')}"
            [route] = re.findall(rf"^Definition ({prefix}_d[0-9]+_RouteCounter)\b", gallina, re.MULTILINE)
            [ctor] = re.findall(rf"^Definition ({prefix}_d[0-9]+_Box_ctor)\b", gallina, re.MULTILINE)
            proof = f"""
Theorem counter_payload : forall sample : nat,
  {namespace}.{route} sample = @{namespace}.{ctor} nat {grade} sample.
Proof. intro sample. reflexivity. Qed.
Print Assumptions counter_payload.
"""
            unit, used_prelude = rocq_cache.use_cached_prelude(gallina + proof, directory, compiler=compiler)
            path = directory / f"{name}.v"
            path.write_text(unit, encoding="utf-8")
            if wrong_value:
                result = subprocess.run([*compiler, path.name], cwd=directory, check=False,
                                        capture_output=True, timeout=180)
                ensure(result.returncode != 0 and b"Unable to unify" in result.stderr,
                       f"the payload oracle did not reject the well-typed wrong counter: {result.stderr!r}")
            else:
                report = _kernel(directory, [*compiler, path.name])
                solver_ledger.audit(report, 1, name, ())
                rocq_cache.check_kernel(directory, ["HoldFastPrelude", name] if used_prelude else [name])
            return checked_at - started, time.perf_counter() - checked_at

        def revised(text: str, grade: int) -> str:
            return text.replace(", 2>", f", {grade}>").replace("NatExact(2)", f"NatExact({grade})")

        previous_manual = None
        saved_declarations = 0
        for grade in revisions:
            baseline = revised(manual, grade)
            consumer = revised(client, grade)
            manual_format = prepare(baseline, consumer)
            if previous_manual is not None:
                ensure(baseline != previous_manual, "the revised grade never reached the handwritten conversion")
                saved_declarations += 1
                previous_bundle = bundle.read_bytes()
                _command("build-package", workspace, lock, "--output", bundle, refusal="stale")
                ensure(bundle.read_bytes() == previous_bundle, "a stale lock replaced the prior telemetry bundle")
            previous_manual = baseline
            manual_build, manual_replay = replay(f"Manual{grade}", grade)

            started = time.perf_counter()
            derived = graded_combinators.derive_combinator(
                "flatten_box", payload_type=graded_combinators.NAT_TYPE,
                grade=graded_inference.GradeLit(1), inner_grade=graded_inference.GradeLit(grade),
            )
            derivation_time = time.perf_counter() - started
            ensure(hashlib.sha256(derived.holdfast_source.encode()).hexdigest() == derived.source_sha256,
                   "the derived conversion source does not match its recorded digest")
            started = time.perf_counter()
            graded_combinators.verify_combinator(derived)
            certificate_time = time.perf_counter() - started
            generated_format = prepare(derived.holdfast_source, consumer)
            generated_build, generated_replay = replay(f"Generated{grade}", grade)
            print(f"telemetry inner grade {grade}: derive={derivation_time:.6f}s, certificate={certificate_time:.3f}s, "
                  f"manual format/build/replay={manual_format:.3f}/{manual_build:.3f}/{manual_replay:.3f}s, "
                  f"generated format/build/replay={generated_format:.3f}/{generated_build:.3f}/{generated_replay:.3f}s")
            if grade == revisions[-1]:
                wrong = derived.holdfast_source.replace(">(x),", ">(x + 1),")
                ensure(wrong != derived.holdfast_source, "the payload negative did not exercise the derived conversion")
                prepare(wrong, consumer)
                replay("WrongCounter", grade, wrong_value=True)

        ensure(saved_declarations >= minimum_saved_declarations, "the generated conversion did not save a repair")
        forbidden = graded_combinators.try_derive_combinator(
            "flatten_box", payload_type=graded_combinators.BaseType("OwnedCounter", duplicable=False, owned=True),
            grade=graded_inference.GradeLit(1), inner_grade=graded_inference.GradeLit(revisions[-1]),
        )
        ensure(isinstance(forbidden, graded_combinators.CombinatorRefusal) and forbidden.kind == "authority",
               f"the same conversion scaled a non-duplicable payload: {forbidden}")


def cases() -> list[Case]:
    return [
        Case("independent locked client, kernel readings and label evolution", _client_upgrade, lane="toolchain"),
        Case("qualified imports compose with dependencies across an added export", _namespace_edition, lane="toolchain"),
        Case("sibling instance coherence, declaration ownership and import order", _closure_coherence, lane="toolchain"),
        Case("locked client proof across opaque implementation and public law changes",
             _opaque_provider_upgrade, lane="toolchain"),
        Case("closed proof composes nested opaque calls across a locked boundary",
             _composed_preconditions, lane="toolchain"),
        Case("bounded synthesis trial for the locked scale calibration", _calibration_synthesis_trial, lane="toolchain"),
        Case("derived modality trial for the locked telemetry counter", _telemetry_combinator_trial, lane="toolchain"),
    ]
