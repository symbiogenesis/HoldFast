# SPDX-License-Identifier: Apache-2.0
"""Replay exact-natural type-use irrelevance and the audio routing comparison."""

import contextlib
import io
import json
import math
import re
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Literal
from unittest.mock import patch

from tests.harness import TOOLS, Case, ensure
from tests.test_holdfast_packages import _write
from toolchain import graded_source, packages, proofenv, rocq_cache, solver_ledger
from toolchain.cli.holdfast_parser import main as parser_main

INDEPENDENT_CASES = True


def _type_irrelevance() -> None:
    audited = (
        "zero_type_use",
        "zero_type_var_use",
        "zero_use_preserves_row",
        "checked_zero_type_use",
        "checked_zero_type_var_use",
    )
    compiler = [*proofenv.rocq_command(), "-q"]
    with tempfile.TemporaryDirectory(prefix="holdfast-type-use-") as temporary:
        directory = Path(temporary)
        rocq_cache.materialize_repo_units(
            TOOLS.parent,
            directory,
            ("graded_pure.v", "graded_type_irrelevance.v"),
            compiler=compiler,
        )
        audit = directory / "TypeUseAudit.v"
        audit.write_text("Require Import graded_type_irrelevance.\n" + "".join(
            f"Print Assumptions GradedTypeIrrelevance.{name}.\n" for name in audited), encoding="utf-8")
        result = subprocess.run([*compiler, audit.name], cwd=directory, capture_output=True,
                                text=True, encoding="utf-8", check=True, timeout=30)
        solver_ledger.audit(result.stdout, len(audited), "GradedTypeIrrelevance", ())
        rocq_cache.check_kernel(directory, ["graded_type_irrelevance"])


def _parser_command(arguments: list[str]) -> tuple[int, str, str]:
    output, error = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(output), contextlib.redirect_stderr(error):
        status = parser_main(arguments)
    return status, output.getvalue(), error.getvalue()


def _fmt(path: Path) -> None:
    status, _, error = _parser_command(["fmt", str(path), "--syntax-only"])
    ensure(status == 0, error)


def _check_audio_route_behavior(directory: Path, name: str, gallina: str) -> float:
    erased_theorems = [
        line.split()[1] for line in gallina.splitlines()
        if line.startswith("Theorem ") and "_erased_" in line and "_correspondence" in line
    ]
    proof = directory / f"{name}.v"
    unit_text, _ = rocq_cache.use_cached_prelude(gallina + """
Import HoldFast_GradedAudioRoute.
Theorem stereo_route_returns_samples :
  forall (period label_count : nat)
    (stereo : @holdfast_Vec nat ((period + 1) + (period + 1)))
    (labels : @holdfast_Vec nat label_count),
    holdfast_d1_StereoRoute period label_count stereo labels = stereo.
Proof. reflexivity. Qed.
Print Assumptions stereo_route_returns_samples.
""" + "".join(f"Print Assumptions {thm}.\n" for thm in erased_theorems), directory)
    proof.write_text(unit_text, encoding="utf-8")
    started = time.perf_counter()
    checked = subprocess.run([*proofenv.rocq_command(), "-q", proof.name], cwd=directory,
                             capture_output=True, text=True, encoding="utf-8", check=True, timeout=30)
    elapsed = time.perf_counter() - started
    solver_ledger.audit(checked.stdout, 1 + len(erased_theorems), f"{name} behavior", ())
    return elapsed


def _audio_route() -> None:
    fixture = TOOLS / "tests" / "fixtures" / "graded-audio-route.hf"
    source = fixture.read_text(encoding="utf-8")
    grade_annotations = re.compile(r" @ NatExact\([0-9]+\)")
    status, output, error = _parser_command(["check-grades", str(fixture), "StereoRoute"])
    ensure(status == 0, error)
    report = json.loads(output)
    binders = report["binders"]
    demands = [(binder["name"], binder["computation"], binder["type"]) for binder in binders]
    ensure(demands == [("period", 0, 4), ("labelCount", 0, 1), ("stereo", 1, 0),
                       ("channelLabels", 0, 0)], f"wrong audio route demands: {demands}")
    period = {"name": "period", "span": binders[0]["span"], "uses": 2}
    label_count = {"name": "labelCount", "span": binders[1]["span"], "uses": 1}
    ensure(binders[2]["annotation_type_uses"] == report["result_type_uses"] == [period],
           "stereo input and result lost their shared period")
    ensure(binders[3]["annotation_type_uses"] == [label_count], "label input lost its independent count")
    ensure(report["dependencies"] == ["RouteInputs"], "audio router must use the parameterized route")

    with tempfile.TemporaryDirectory(prefix="holdfast-audio-route-") as temporary:
        directory = Path(temporary)
        baseline = directory / "AudioRoute.hf"
        baseline_text, annotations = grade_annotations.subn("", source)
        ensure(annotations == 12, "baseline changed the audio route annotation budget")
        baseline.write_text(baseline_text, encoding="utf-8")
        route_metrics: dict[str, dict[str, float | int]] = {}
        for path, name, key, ann_count in (
            (baseline, "AudioRouteBaseline", "fixed_mode", 0),
            (fixture, "AudioRouteGraded", "graded", annotations),
        ):
            started = time.perf_counter()
            status, gallina, error = _parser_command(["elaborate", str(path)])
            elab_s = time.perf_counter() - started
            ensure(status == 0, error)
            if key == "graded":
                ensure("_erased_StereoRoute_correspondence" in gallina,
                       "missing CBV erasure correspondence for StereoRoute")
            replay_s = _check_audio_route_behavior(directory, name, gallina)
            route_metrics[key] = {
                "annotations": ann_count,
                "elaborate_s": elab_s,
                "replay_s": replay_s,
            }

        stale = source.replace("RouteInputs()(period + 1, labelCount)", "RouteInputs()(period, labelCount)")
        graded_stale = directory / "GradedStale.hf"
        graded_stale.write_text(stale, encoding="utf-8")
        status, output, error = _parser_command(["elaborate", str(graded_stale)])
        ensure(status == 1 and not output and "declared dependent type" in error, error)
        baseline.write_text(grade_annotations.sub("", stale), encoding="utf-8")
        status, output, error = _parser_command(["elaborate", str(baseline)])
        ensure(status == 1 and not output and "dependent indices are not definitionally equal" in error, error)

        bad_allowance = source.replace("samples @ NatExact(1)", "samples @ NatExact(0)")
        ensure(grade_annotations.sub("", bad_allowance) == baseline_text, "allowance control changed behavior")
        graded_stale.write_text(bad_allowance, encoding="utf-8")
        status, output, error = _parser_command(["elaborate", str(graded_stale)])
        ensure(status == 1 and not output and "fails exact computation demand" in error, error)
        route_metrics["fixed_mode"]["repair_edits"] = 2
        route_metrics["graded"]["repair_edits"] = 2
        ensure(
            route_metrics["graded"]["annotations"] == 12
            and route_metrics["fixed_mode"]["annotations"] == 0
            and all(math.isfinite(float(v)) for m in route_metrics.values() for v in m.values()),
            f"invalid StereoRoute Q25by comparison metrics: {route_metrics}",
        )


def _locked_grading() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-graded-package-") as temporary:
        workspace = Path(temporary)
        source = _write(workspace, "main", "v1", {}, "GradedLocked") / "module.hf"
        text = "module GradedLocked;\npublic definition Nat Twice(Nat n @ NatExact(2)) => n + n;\n"
        source.write_text(text, encoding="utf-8")
        _fmt(source)
        lock = workspace / "holdfast.lock.json"
        bundle = workspace / "checked.json"
        lock_command = ["lock-package", str(workspace), "main", "v1", "--output", str(lock)]
        build_command = ["build-package", str(workspace), str(lock), "--output", str(bundle)]
        status, _, error = _parser_command(lock_command)
        ensure(status == 0, error)
        status, _, error = _parser_command(build_command)
        ensure(status == 0, error)
        checked = bundle.read_bytes()
        emitted = json.loads(checked)["modules"]["GradedLocked"]
        ensure("Graded replay Twice NatExact: SHA256" in emitted, "locked build lost its grade receipt")

        source.write_text(text.replace("NatExact(2)", "NatExact(1)"), encoding="utf-8")
        _fmt(source)
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "stale" in error, error)
        status, _, error = _parser_command(lock_command)
        ensure(status == 0, error)
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "fails exact computation demand" in error, error)
        ensure(bundle.read_bytes() == checked, "failed graded build changed the retained bundle")


def _locked_graded_import() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-graded-import-") as temporary:
        workspace = Path(temporary)
        lib = _write(workspace, "library", "v1", {}, "SignedGrade") / "module.hf"
        client = _write(workspace, "main", "v1", {"library": "v1"}, "GradeClient") / "module.hf"
        provider = ("module SignedGrade;\n"
                    "public definition Vec<Nat, (n + n)> Preserve(Nat n @ NatExact(0),\n"
                    "    Vec<Nat, (n + n)> samples @ NatExact(1)) => samples;\n")
        consumer = ("module GradeClient;\nimport SignedGrade as Provider;\n"
                    "public definition Vec<Nat, (n + n)> Route(Nat n @ NatExact(0),\n"
                    "    Vec<Nat, (n + n)> samples @ NatExact(1)) => Provider.Preserve(n, samples);\n")
        lock = workspace / "holdfast.lock.json"
        bundle = workspace / "checked.json"
        lock_command = ["lock-package", str(workspace), "main", "v1", "--output", str(lock)]
        build_command = ["build-package", str(workspace), str(lock), "--output", str(bundle)]

        def relock() -> None:
            if client.is_file():
                _fmt(client)
            status, _, error = _parser_command(lock_command)
            ensure(status == 0, error)

        def checked_client() -> str:
            relock()
            status, _, error = _parser_command(build_command)
            ensure(status == 0, error)
            emitted = str(json.loads(bundle.read_bytes())["modules"]["GradeClient"])
            return next(line for line in emitted.splitlines() if "Graded replay Route NatExact" in line)

        lib.write_text(provider, encoding="utf-8")
        client.write_text(consumer, encoding="utf-8")
        first = checked_client()
        client.write_text(consumer.replace("as Provider;", "{ Preserve as Keep };")
                          .replace("Provider.Preserve", "Keep"), encoding="utf-8")
        checked_client()
        client.write_text(consumer, encoding="utf-8")
        ensure(checked_client() == first, "identical source closures produced different grade evidence")

        manifest = client.parent / packages.MANIFEST
        original_manifest = manifest.read_text(encoding="utf-8")
        alternative = _write(workspace, "library", "v2", {}, "SignedGrade") / "module.hf"
        alternative.write_text(provider, encoding="utf-8")
        manifest.write_text(original_manifest.replace('library = "v1"', 'library = "v2"'), encoding="utf-8")
        ensure(checked_client() != first, "different provider identity reused the client grade receipt")
        manifest.write_text(original_manifest, encoding="utf-8")
        relock()

        lib.write_text(provider + "\n", encoding="utf-8")
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "stale" in error, error)
        ensure(checked_client() != first, "changed provider source did not invalidate the client grade receipt")
        checked = bundle.read_bytes()

        lib.write_text(provider.replace("NatExact", "NatBound"), encoding="utf-8")
        relock()
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "requires the NatBound grade domain" in error, error)

        lib.write_text(provider, encoding="utf-8")
        client.write_text(consumer.replace("Preserve(n, samples)", "Preserve(n + n, samples)"), encoding="utf-8")
        relock()
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "computation demand or natural-index checking" in error, error)
        ensure(bundle.read_bytes() == checked, "invalid graded import changed the retained bundle")


def _locked_transitive_grade_import() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-graded-closure-") as temporary:
        workspace = Path(temporary)
        leaf = _write(workspace, "leaf", "v1", {}, "GradeLeaf") / "module.hf"
        relay = _write(workspace, "relay", "v1", {"leaf": "v1"}, "GradeRelay") / "module.hf"
        client = _write(workspace, "main", "v1", {"relay": "v1"}, "GradeRoot") / "module.hf"
        provider = ("module GradeLeaf;\n"
                    "public definition Vec<Nat, (left + left)> Preserve(\n"
                    "    Nat left @ NatExact(0), Nat right @ NatExact(0),\n"
                    "    Vec<Nat, (left + left)> samples @ NatExact(1)) => samples;\n")
        leaf.write_text(provider, encoding="utf-8")
        relay.write_text("module GradeRelay;\nimport GradeLeaf { Preserve as Keep };\n"
                         "definition Vec<Nat, (n + n)> Local(Nat n @ NatExact(0),\n"
                         "    Vec<Nat, (n + n)> samples @ NatExact(1)) => Keep(n, n, samples);\n"
                         "public definition Vec<Nat, (n + n)> Pass(Nat n @ NatExact(0),\n"
                         "    Vec<Nat, (n + n)> samples @ NatExact(1)) => Local(n, samples);\n",
                         encoding="utf-8")
        client.write_text("module GradeRoot;\nimport GradeRelay as Relay;\n"
                          "public definition Vec<Nat, (n + n)> Route(Nat n @ NatExact(0),\n"
                          "    Vec<Nat, (n + n)> samples @ NatExact(1)) => Relay.Pass(n, samples);\n",
                          encoding="utf-8")
        lock = workspace / "holdfast.lock.json"
        bundle = workspace / "checked.json"
        lock_command = ["lock-package", str(workspace), "main", "v1", "--output", str(lock)]
        build_command = ["build-package", str(workspace), str(lock), "--output", str(bundle)]

        def relock() -> None:
            if client.is_file():
                _fmt(client)
            status, _, error = _parser_command(lock_command)
            ensure(status == 0, error)

        def checked_route() -> str:
            relock()
            status, _, error = _parser_command(build_command)
            ensure(status == 0, error)
            emitted = str(json.loads(bundle.read_bytes())["modules"]["GradeRoot"])
            return next(line for line in emitted.splitlines() if "Graded replay Route NatExact" in line)

        first = checked_route()
        leaf.write_text(provider.replace("left + left", "right + right"), encoding="utf-8")
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "stale" in error, error)
        ensure(checked_route() != first, "changed transitive type demand reused the root grade receipt")
        checked = bundle.read_bytes()

        leaf.write_text(provider.replace("samples @ NatExact(1)", "samples @ NatExact(0)"), encoding="utf-8")
        relock()
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "fails exact computation demand" in error, error)
        ensure(bundle.read_bytes() == checked, "invalid transitive grade changed the retained bundle")


def _locked_graded_callback_import() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-graded-callback-") as temporary:
        workspace = Path(temporary)
        lib = _write(workspace, "library", "v1", {}, "CallbackProvider") / "module.hf"
        client = _write(workspace, "main", "v1", {"library": "v1"}, "CallbackClient") / "module.hf"
        provider = ("module CallbackProvider;\n"
                    "public definition Nat Twice(Nat n @ NatExact(2)) => n + n;\n"
                    "public definition Nat Apply(Fn(Nat x @ NatExact(2)) -> Nat f @ NatExact(1),\n"
                    "    Nat n @ NatExact(2)) => f(n);\n")
        consumer = ("module CallbackClient;\nimport CallbackProvider as Provider;\n"
                    "public definition Nat UseNamed(Nat n @ NatExact(2)) => Provider.Apply(Provider.Twice, n);\n"
                    "public definition Nat UseLambda(Nat n @ NatExact(2)) =>\n"
                    "    Provider.Apply((Nat x @ NatExact(2)) => x + x, n);\n")
        lock = workspace / "holdfast.lock.json"
        bundle = workspace / "checked.json"
        lock_command = ["lock-package", str(workspace), "main", "v1", "--output", str(lock)]
        build_command = ["build-package", str(workspace), str(lock), "--output", str(bundle)]

        def relock() -> None:
            if client.is_file():
                _fmt(client)
            status, _, error = _parser_command(lock_command)
            ensure(status == 0, error)

        lib.write_text(provider, encoding="utf-8")
        client.write_text(consumer, encoding="utf-8")
        relock()
        status, _, error = _parser_command(build_command)
        ensure(status == 0, error)
        checked = bundle.read_bytes()
        emitted = str(json.loads(checked)["modules"]["CallbackClient"])
        ensure("Graded replay UseNamed NatExact: SHA256" in emitted
               and "Graded replay UseLambda NatExact: SHA256" in emitted,
               "locked higher-order graded build lost its grade receipt")

        client.write_text("module CallbackClient;\nimport CallbackProvider as Provider;\n"
                          "public definition Nat Unchecked(Nat n) => Provider.Apply((Nat x) => x, n);\n",
                          encoding="utf-8")
        relock()
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "accepts a graded callback and requires a checked caller" in error, error)

        client.write_text(consumer.replace("(Nat x @ NatExact(2)) => x + x", "(Nat x @ NatExact(1)) => x"),
                          encoding="utf-8")
        relock()
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "fails exact computation demand" in error, error)
        ensure(bundle.read_bytes() == checked, "invalid higher-order graded import changed the retained bundle")

        client.write_text(consumer, encoding="utf-8")
        lib.write_text(
            provider.replace("Nat x @ NatExact(2)", "Nat x @ NatExact(1)").replace("Nat n @ NatExact(2)", "Nat n @ NatExact(1)"),
            encoding="utf-8",
        )
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "stale" in error, error)
        relock()
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "fails exact computation demand" in error, error)
        ensure(bundle.read_bytes() == checked, "provider callback change corrupted the retained bundle")


def _locked_graded_type_import() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-graded-type-import-") as temporary:
        workspace = Path(temporary)
        lib = _write(workspace, "library", "v1", {}, "TypeProvider") / "module.hf"
        client = _write(workspace, "main", "v1", {"library": "v1"}, "TypeClient") / "module.hf"
        provider = ("module TypeProvider;\n"
                    "public definition a Identity(Type a @ NatExact(0), a x @ NatExact(1)) => x;\n")
        consumer = ("module TypeClient;\nimport TypeProvider as Provider;\n"
                    "public definition Vec<Nat, (n + n)> Route(Nat n @ NatExact(0),\n"
                    "    Vec<Nat, (n + n)> samples @ NatExact(1)) => Provider.Identity(type Vec<Nat, (n + n)>, samples);\n")
        lock = workspace / "holdfast.lock.json"
        bundle = workspace / "checked.json"
        lock_command = ["lock-package", str(workspace), "main", "v1", "--output", str(lock)]
        build_command = ["build-package", str(workspace), str(lock), "--output", str(bundle)]

        def relock() -> None:
            if client.is_file():
                _fmt(client)
            status, _, error = _parser_command(lock_command)
            ensure(status == 0, error)

        def checked_route() -> str:
            relock()
            status, _, error = _parser_command(build_command)
            ensure(status == 0, error)
            emitted = str(json.loads(bundle.read_bytes())["modules"]["TypeClient"])
            return next(line for line in emitted.splitlines() if "Graded replay Route NatExact" in line)

        lib.write_text(provider, encoding="utf-8")
        client.write_text(consumer, encoding="utf-8")
        first = checked_route()
        client.write_text(consumer.replace("as Provider;", "{ Identity as KeepId };")
                          .replace("Provider.Identity", "KeepId"), encoding="utf-8")
        checked_route()
        client.write_text(consumer, encoding="utf-8")
        ensure(checked_route() == first, "identical type-polymorphic closure produced different grade receipts")
        checked = bundle.read_bytes()

        lib.write_text(provider + "\n", encoding="utf-8")
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "stale" in error, error)
        ensure(checked_route() != first, "provider edit did not invalidate the type-polymorphic client receipt")
        checked = bundle.read_bytes()

        lib.write_text(provider.replace("NatExact", "NatBound"), encoding="utf-8")
        relock()
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "requires the NatBound grade domain" in error, error)

        lib.write_text(provider, encoding="utf-8")
        client.write_text(consumer.replace("type Vec<Nat, (n + n)>", "type Type"), encoding="utf-8")
        relock()
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "computation demand or natural-index checking" in error, error)
        ensure(bundle.read_bytes() == checked, "invalid type-polymorphic import changed the retained bundle")


def _locked_dependent_partial_callback() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-graded-partial-callback-") as temporary:
        workspace = Path(temporary)
        lib = _write(workspace, "library", "v1", {}, "DependentProvider") / "module.hf"
        client = _write(workspace, "main", "v1", {"library": "v1"}, "DependentClient") / "module.hf"
        provider = """module DependentProvider;
public definition Fn(Nat length @ NatExact(0),
    Fn(Vec<Nat, length> input @ NatExact(1)) -> Vec<Nat, length> transform @ NatExact(1),
    Vec<Nat, length> values @ NatExact(1)) -> Vec<Nat, length> PreserveLength() =>
    (Nat size @ NatExact(0),
        Fn(Vec<Nat, size> input @ NatExact(1)) -> Vec<Nat, size> apply @ NatExact(1),
        Vec<Nat, size> items @ NatExact(1)) => apply(input: items);
"""
        consumer = """module DependentClient;
import DependentProvider as Provider;
public definition Vec<Nat, (n + n)> Route(Nat n @ NatExact(0), Vec<Nat, (n + n)> values @ NatExact(1)) =>
    let Fn(Vec<Nat, (n + n)> input @ NatExact(1)) -> Vec<Nat, (n + n)> transform @ NatExact(1) =
        (copy @ NatExact(1)) => copy
    in Provider.PreserveLength()(length: n + n)(transform: transform, values: values);
"""
        lock = workspace / "holdfast.lock.json"
        bundle = workspace / "checked.json"
        lock_command = ["lock-package", str(workspace), "main", "v1", "--output", str(lock)]
        build_command = ["build-package", str(workspace), str(lock), "--output", str(bundle)]

        def relock() -> None:
            _fmt(client)
            status, _, error = _parser_command(lock_command)
            ensure(status == 0, error)

        def build() -> str:
            status, _, error = _parser_command(build_command)
            ensure(status == 0, error)
            return str(json.loads(bundle.read_bytes())["modules"]["DependentClient"])

        def check_provider_rows(type_uses: int) -> None:
            status, output, error = _parser_command(["check-grades", str(lib), "PreserveLength"])
            ensure(status == 0, error)
            report = json.loads(output)
            length, transform, values = report["binders"]
            ensure([(binder["name"], binder["computation"], binder["type"])
                    for binder in (length, transform, values)]
                   == [("length", 0, 4 * type_uses), ("transform", 1, 0), ("values", 1, 0)],
                   "provider computation or type demand changed unexpectedly")
            row = {"name": "length", "span": length["span"], "uses": type_uses}
            ensure(transform["annotation_type_uses"] == [{**row, "uses": 2 * type_uses}]
                   and values["annotation_type_uses"] == report["result_type_uses"] == [row],
                   "provider lost dependent callback, sample, or result type rows")

        lib.write_text(provider, encoding="utf-8")
        client.write_text(consumer, encoding="utf-8")
        check_provider_rows(1)
        relock()
        emitted = build()
        receipt = next(line for line in emitted.splitlines() if "Graded replay Route NatExact" in line)
        checked = bundle.read_bytes()
        [module_name] = re.findall(r"^Module (HoldFastPackage_\S+)\.", emitted, re.MULTILINE)
        [route] = re.findall(r"^Definition (\S+_Route) :", emitted, re.MULTILINE)
        proof, _ = rocq_cache.use_cached_prelude(
            emitted + f"""
Import {module_name}.
Theorem route_preserves_values :
  forall n (values : @holdfast_Vec nat (n + n)), {route} n values = values.
Proof. reflexivity. Qed.
Print Assumptions route_preserves_values.
""",
            workspace,
        )
        (workspace / "DependentCallback.v").write_text(proof, encoding="utf-8")
        replay = subprocess.run([*proofenv.rocq_command(), "-q", "DependentCallback.v"], cwd=workspace,
                                capture_output=True, text=True, encoding="utf-8", check=True, timeout=30)
        solver_ledger.audit(replay.stdout, 1, "DependentClient", ())
        rocq_cache.check_kernel(workspace, ["DependentCallback"])

        for edited_call, diagnostic in (
            ("(size: n + n)(transform: transform, values: values)", "expected argument label 'length', got 'size'"),
            ("(length: n + n)(transform: transform, values)", "positional arguments cannot follow a named argument"),
        ):
            client.write_text(consumer.replace("(length: n + n)(transform: transform, values: values)", edited_call),
                              encoding="utf-8")
            relock()
            status, output, error = _parser_command(build_command)
            ensure(status == 1 and not output and diagnostic in error, error)
            ensure(bundle.read_bytes() == checked, "invalid argument labels replaced the checked bundle")

        client.write_text(consumer.replace("copy @ NatExact(1)", "copy @ NatExact(0)"), encoding="utf-8")
        relock()
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "fails exact computation demand" in error, error)
        ensure(bundle.read_bytes() == checked, "bad callback allowance replaced the checked bundle")
        client.write_text(consumer, encoding="utf-8")
        relock()

        lib.write_text(provider.replace("Nat, length", "Nat, (length + length)")
                       .replace("Nat, size", "Nat, (size + size)"), encoding="utf-8")
        check_provider_rows(2)
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "stale" in error, error)
        relock()
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "differs from the declared dependent type" in error, error)
        ensure(bundle.read_bytes() == checked, "incompatible provider extent replaced the checked bundle")

        client.write_text(consumer.replace("Nat, (n + n)", "Nat, ((n + n) + (n + n))"), encoding="utf-8")
        relock()
        repaired = build()
        ensure(receipt != next(line for line in repaired.splitlines() if "Graded replay Route NatExact" in line),
               "updated provider type demand reused the old client receipt")


def _locked_simultaneous_grade_substitution() -> None:
    provider = """module SubstitutionProvider;
public definition Fn(Nat left @ DOMAIN(0), Nat right @ DOMAIN(0),
    Vec<Nat, left> leading @ DOMAIN(0), Vec<Nat, (left + right)> samples @ DOMAIN(1),
    Fn(Vec<Nat, (left + right)> input @ DOMAIN(1)) -> Vec<Nat, (left + right)> callback @ DOMAIN(1))
    -> Vec<Nat, (left + right)> Route() =>
    (Nat a @ DOMAIN(0), Nat b @ DOMAIN(0), Vec<Nat, a> pre @ DOMAIN(0), Vec<Nat, (a + b)> values @ DOMAIN(1),
        Fn(Vec<Nat, (a + b)> input @ DOMAIN(1)) -> Vec<Nat, (a + b)> op @ DOMAIN(1)) => op(input: values);
"""
    consumer = """module SubstitutionClient;
import SubstitutionProvider as Provider;
public definition Fn(Vec<Nat, (n + n)> leading @ DOMAIN(0), Vec<Nat, ((n + n) + (n + m))> samples @ DOMAIN(1),
    Fn(Vec<Nat, ((n + n) + (n + m))> input @ DOMAIN(1)) -> Vec<Nat, ((n + n) + (n + m))> callback @ DOMAIN(1))
    -> Vec<Nat, ((n + n) + (n + m))> Specialize(Nat n @ DOMAIN(0), Nat m @ DOMAIN(0)) =>
    Provider.Route()(left: n + n, right: n + m);
"""
    for domain in ("NatExact", "NatBound"):
        with tempfile.TemporaryDirectory(prefix="holdfast-graded-substitution-") as temporary:
            workspace = Path(temporary)
            lib = _write(workspace, "library", "v1", {}, "SubstitutionProvider") / "module.hf"
            client = _write(workspace, "main", "v1", {"library": "v1"}, "SubstitutionClient") / "module.hf"
            lock = workspace / "holdfast.lock.json"
            bundle = workspace / "checked.json"
            lock_command = ["lock-package", str(workspace), "main", "v1", "--output", str(lock)]
            build_command = ["build-package", str(workspace), str(lock), "--output", str(bundle)]

            lib.write_text(provider.replace("DOMAIN", domain), encoding="utf-8")
            client.write_text(consumer.replace("DOMAIN", domain), encoding="utf-8")
            _fmt(lib)
            _fmt(client)
            status, _, error = _parser_command(lock_command)
            ensure(status == 0, error)

            certificate = _build_with_grade_certificate(build_command, "Specialize")
            checked_bundle = bundle.read_bytes()
            _check_locked_substitution_rows(workspace, *certificate)

            edited_provider = provider.replace("left + right", "left + left").replace("a + b", "a + a")
            lib.write_text(edited_provider.replace("DOMAIN", domain), encoding="utf-8")
            _fmt(lib)
            status, output, error = _parser_command(["check-grades", str(lib), "Route", "--domain", domain])
            ensure(status == 0, error)
            report = json.loads(output)
            ensure([binder["computation"] for binder in report["binders"]] == [0, 0, 0, 1, 1],
                   "provider dependency edit changed its declared computation allowances")
            ensure([row["name"] for row in report["result_type_uses"]] == ["left"],
                   "edited result still depends on the second index")
            status, output, error = _parser_command(build_command)
            ensure(status == 1 and not output and "stale" in error, error)
            status, _, error = _parser_command(lock_command)
            ensure(status == 0, error)
            status, output, error = _parser_command(build_command)
            diagnostic = ("differs from the declared dependent type" if domain == "NatExact"
                          else "binder 'm' fails bounded type-use demand")
            ensure(status == 1 and not output and diagnostic in error, error)
            ensure(bundle.read_bytes() == checked_bundle, "provider substitution edit replaced the checked bundle")


def _build_with_grade_certificate(build_command: list[str], name: str) -> tuple[int, str]:
    certificates: list[tuple[int, str]] = []
    replay_check = graded_source.ModuleReplay.check

    def capture_checked_certificate(
        replay: graded_source.ModuleReplay, declaration: graded_source.Node,
        resolve_import: graded_source.GradeResolver,
    ) -> tuple[set[int], str | None]:
        result = replay_check(replay, declaration, resolve_import)
        definition = replay.last_definition
        if definition is not None and definition.name == name:
            certificates.append((definition.index, replay.definition_certificates[name]))
        return result

    with patch.object(graded_source.ModuleReplay, "check", capture_checked_certificate):
        status, _, error = _parser_command(build_command)
    ensure(status == 0, error)
    [certificate] = certificates
    return certificate


def _check_locked_substitution_rows(directory: Path, definition: int, certificate: str) -> None:
    compiler = [*proofenv.rocq_command(), "-q"]
    rocq_cache.materialize_repo_units(
        TOOLS.parent, directory, ("graded_pure.v", "graded_domains.v", "graded_core.v", "graded_core_source.v"),
        compiler=compiler,
    )
    unit = directory / "LockedSubstitution.v"
    proof = certificate + f"""
Fixpoint substitution_rows (env : cenv _D) (ty : cty _D) : result (list (list (grade _D))) (grade_error _D) :=
  match ty with
  | CPi x _ _ dom cod =>
      let* row := ctype_demand env dom in
      let* rest := substitution_rows ({{| cbinder := x; cannotation := dom; ctype_uses := row |}} :: env) cod in
      Ok (row :: rest)
  | _ => let* row := ctype_demand env ty in Ok [row]
  end.
Theorem locked_substitution_agrees :
  let env := source_open_env_{definition} in
  match core_infer env source_open_term_{definition} with
  | Ok j => cty_alpha_eqb (cresult_type j) source_open_type_{definition} = true /\\
      ccomp_demand j = [0; 0] /\\ ctype_demand_row j = [4; 14] /\\
      substitution_rows env (cresult_type j) = Ok [[0; 2]; [0; 1; 3]; [0; 0; 2; 6]; [0; 0; 0; 1; 3]]
  | Err _ => False
  end.
Proof. vm_compute. repeat split. Qed.
Redirect "LockedSubstitutionAssumptions" Print Assumptions locked_substitution_agrees.
"""
    unit.write_text(proof, encoding="utf-8")
    replay = subprocess.run([*compiler, unit.name], cwd=directory, capture_output=True,
                            text=True, encoding="utf-8", check=False, timeout=30)
    ensure(replay.returncode == 0, replay.stderr)
    solver_ledger.audit((directory / "LockedSubstitutionAssumptions.out").read_text(encoding="utf-8"),
                        1, "locked substitution", ())
    rocq_cache.check_kernel(directory, ["LockedSubstitution"])

    unit.write_text(proof.replace("[0; 0; 0; 1; 3]]", "[0; 0; 0; 0; 3]]"), encoding="utf-8")
    refused = subprocess.run([*compiler, unit.name], cwd=directory, capture_output=True,
                             text=True, encoding="utf-8", check=False, timeout=30)
    ensure(refused.returncode != 0 and "incomplete proof" in refused.stderr,
           f"Rocq did not refuse the stale result dependency row: {refused.stderr}")


def _locked_indexed_record_callbacks() -> None:
    provider = """module FrameProvider;
public definition Vec<Nat, (length + length)> Keep(Nat length @ NatExact(0),
    Vec<Nat, (length + length)> input @ NatExact(1)) => input;
public definition Nat Double(Nat value @ NatExact(2)) => value + value;
"""
    consumer = """module FrameClient;
import FrameProvider as Provider;
record Frame(Nat Extent, Vec<Nat, (Extent + Extent)> Samples);
public definition (Fn(Vec<Nat, (n + n)> input @ NatExact(1)) -> Vec<Nat, (n + n)>, Nat,
    Fn(Vec<Nat, (n + n)> input @ NatExact(1)) -> Vec<Nat, (n + n)>)
UseFrame(Nat n @ NatExact(0, 10), Vec<Nat, (n + n)> samples @ NatExact(0)) =>
    match (Frame(n, samples)) as whole :
        (Fn(Vec<Nat, (whole.Extent + whole.Extent)> input @ NatExact(1)) -> Vec<Nat, (whole.Extent + whole.Extent)>,
        Nat, Fn(Vec<Nat, (whole.Extent + whole.Extent)> input @ NatExact(1)) -> Vec<Nat, (whole.Extent + whole.Extent)>) {
        Frame(extent, payload) => ((copy @ NatExact(1)) => Provider.Keep(extent, copy), 7,
            (again @ NatExact(1)) => Provider.Keep(extent, again)),
    };
definition Nat ApplyPair(Fn(Nat value @ NatExact(2)) -> Nat apply @ NatExact(1),
    Nat first @ NatExact(2), Nat second @ NatExact(2)) =>
    let (left, right) = (first, second) in apply(left + right);
public definition Nat DoublePair(Nat first @ NatExact(2), Nat second @ NatExact(2)) =>
    ApplyPair(Provider.Double, first, second);
"""
    with tempfile.TemporaryDirectory(prefix="holdfast-indexed-record-callbacks-") as temporary:
        workspace = Path(temporary)
        lib = _write(workspace, "library", "v1", {}, "FrameProvider") / "module.hf"
        client = _write(workspace, "main", "v1", {"library": "v1"}, "FrameClient") / "module.hf"
        lock = workspace / "holdfast.lock.json"
        bundle = workspace / "checked.json"
        lock_command = ["lock-package", str(workspace), "main", "v1", "--output", str(lock)]
        build_command = ["build-package", str(workspace), str(lock), "--output", str(bundle)]

        def relock() -> None:
            status, _, error = _parser_command(lock_command)
            ensure(status == 0, error)

        kernel_units: list[str] = []
        for domain in ("NatExact", "NatBound"):
            if domain == "NatExact":
                provider_source, consumer_source = provider, consumer
            else:
                provider_source, consumer_source = (
                    source.replace("NatExact(1)", "NatBound(2)").replace("NatExact", "NatBound")
                    for source in (provider, consumer)
                )
            lib.write_text(provider_source, encoding="utf-8")
            client.write_text(consumer_source, encoding="utf-8")
            _fmt(client)
            relock()
            status, _, error = _parser_command(build_command)
            ensure(status == 0, error)
            checked = bundle.read_bytes()
            modules = json.loads(checked)["modules"]
            emitted = str(modules["FrameClient"])
            ensure(all(f"Graded replay {name} {domain}: SHA256" in str(modules["FrameProvider"])
                       for name in ("Keep", "Double"))
                   and all(f"Graded replay {name} {domain}: SHA256" in emitted
                           for name in ("UseFrame", "ApplyPair", "DoublePair")),
                   "locked frame build omitted provider or caller replay")

            [module_name] = re.findall(r"^Module (HoldFastPackage_\S+)\.", emitted, re.MULTILINE)
            [use_frame] = re.findall(r"^Definition (\S+_UseFrame) :", emitted, re.MULTILINE)
            [double_pair] = re.findall(r"^Definition (\S+_DoublePair) :", emitted, re.MULTILINE)
            proof, _ = rocq_cache.use_cached_prelude(emitted + f"""
Import {module_name}.
Theorem frame_callbacks_preserve_input :
  forall n (samples inputs : @holdfast_Vec nat (n + n)),
    let fields := {use_frame} n samples in
    fst fields inputs = inputs /\\
    fst (snd fields) = 7 /\\
    snd (snd fields) inputs = inputs.
Proof. repeat split; reflexivity. Qed.
Theorem pair_callback_uses_both_fields : forall first second,
  {double_pair} first second = (first + second) + (first + second).
Proof. reflexivity. Qed.
Print Assumptions frame_callbacks_preserve_input.
Print Assumptions pair_callback_uses_both_fields.
""", workspace)
            unit = f"Frame{domain}"
            (workspace / f"{unit}.v").write_text(proof, encoding="utf-8")
            replay = subprocess.run([*proofenv.rocq_command(), "-q", f"{unit}.v"], cwd=workspace,
                                    capture_output=True, text=True, encoding="utf-8", check=True, timeout=30)
            solver_ledger.audit(replay.stdout, 2, unit, ())
            kernel_units.append(unit)

            advertised = 1 if domain == "NatExact" else 2
            for original, replacement, diagnostic in (
                (f"again @ {domain}({advertised})", f"again @ {domain}(0)", "computation demand"),
                (f"first @ {domain}(2), Nat second", f"first @ {domain}(1), Nat second", "computation demand"),
                (f"n @ {domain}(0, 10)", f"n @ {domain}(0, 9)", "type-use demand (expected 9, got 10)"),
                ("whole.Extent + whole.Extent", "whole.Extent + 1", "declared dependent type"),
            ):
                ensure(original in consumer_source, f"missing frame control {original!r}")
                client.write_text(consumer_source.replace(original, replacement, 1), encoding="utf-8")
                _fmt(client)
                relock()
                status, output, error = _parser_command(build_command)
                ensure(status == 1 and not output and diagnostic in error, error)
                ensure(bundle.read_bytes() == checked, "invalid frame client replaced the checked bundle")

            client.write_text(consumer_source, encoding="utf-8")
            _fmt(client)
            relock()
            lib.write_text(provider_source.replace(f"input @ {domain}({advertised})", f"input @ {domain}(0)"),
                           encoding="utf-8")
            status, output, error = _parser_command(build_command)
            ensure(status == 1 and not output and "stale" in error, error)
            relock()
            status, output, error = _parser_command(build_command)
            ensure(status == 1 and not output and "computation demand" in error, error)
            ensure(bundle.read_bytes() == checked, "invalid frame dependency replaced the checked bundle")

        rocq_cache.check_kernel(workspace, kernel_units)


def _locked_exported_indexed_record() -> None:
    provider = """module FrameProvider;
public record Frame(Nat Extent, Vec<Nat, (Extent + Extent)> Samples);
public definition Frame Keep(Frame frame @ NatExact(1)) => frame;
"""
    consumer = """module FrameClient;
import FrameProvider as Provider;
record Frame(Nat Extent, Vec<Nat, (Extent + Extent)> Samples);
public definition Provider.Frame Build(Nat n @ NatExact(1), Vec<Nat, (n + n)> samples @ NatExact(1)) =>
    Provider.Keep(Provider.Frame(n, samples));
public definition (Nat, Vec<Nat, (frame.Extent + frame.Extent)>) Read(Provider.Frame frame @ NatExact(1)) =>
    match (frame) as whole : (Nat, Vec<Nat, (whole.Extent + whole.Extent)>) {
        Provider.Frame(extent, payload) => (extent, payload),
    };
"""
    with tempfile.TemporaryDirectory(prefix="holdfast-exported-indexed-record-") as temporary:
        workspace = Path(temporary)
        lib = _write(workspace, "library", "v1", {}, "FrameProvider") / "module.hf"
        client = _write(workspace, "main", "v1", {"library": "v1"}, "FrameClient") / "module.hf"
        lock = workspace / "holdfast.lock.json"
        bundle = workspace / "checked.json"
        lock_command = ["lock-package", str(workspace), "main", "v1", "--output", str(lock)]
        build_command = ["build-package", str(workspace), str(lock), "--output", str(bundle)]

        def relock() -> None:
            status, _, error = _parser_command(lock_command)
            ensure(status == 0, error)

        kernel_units: list[str] = []
        for domain in ("NatExact", "NatBound"):
            provider_source = provider.replace("NatExact", domain)
            consumer_source = consumer.replace("NatExact", domain)
            lib.write_text(provider_source, encoding="utf-8")
            client.write_text(consumer_source, encoding="utf-8")
            _fmt(client)
            relock()
            status, _, error = _parser_command(build_command)
            ensure(status == 0, error)
            checked = bundle.read_bytes()
            modules = json.loads(checked)["modules"]
            emitted = str(modules["FrameClient"])
            ensure(f"Graded replay Keep {domain}: SHA256" in str(modules["FrameProvider"])
                   and all(f"Graded replay {name} {domain}: SHA256" in emitted for name in ("Build", "Read")),
                   "locked frame build omitted provider or caller replay")

            [module_name] = re.findall(r"^Module (HoldFastPackage_\S+)\.", emitted, re.MULTILINE)
            [build] = re.findall(r"^Definition (\S+_Build) :", emitted, re.MULTILINE)
            [read] = re.findall(r"^Definition (\S+_Read) :", emitted, re.MULTILINE)
            proof, _ = rocq_cache.use_cached_prelude(emitted + f"""
Import {module_name}.
Theorem frame_round_trip :
  forall n (samples : @holdfast_Vec nat (n + n)), {read} ({build} n samples) = (n, samples).
Proof. reflexivity. Qed.
Print Assumptions frame_round_trip.
""", workspace)
            unit = f"Frame{domain}"
            (workspace / f"{unit}.v").write_text(proof, encoding="utf-8")
            replay = subprocess.run([*proofenv.rocq_command(), "-q", f"{unit}.v"], cwd=workspace,
                                    capture_output=True, text=True, encoding="utf-8", check=True, timeout=30)
            solver_ledger.audit(replay.stdout, 1, unit, ())
            kernel_units.append(unit)

            for original, replacement, diagnostic in (
                ("Provider.Frame(extent, payload)", "Frame(extent, payload)", "declared dependent type"),
                ("Provider.Frame(n, samples)", "Frame(n, samples)", "declared dependent record type"),
                (f"frame @ {domain}(1)", f"frame @ {domain}(0)", "computation demand"),
                ("(n + n)> samples", "(n + 1)> samples", "declared dependent type"),
            ):
                ensure(original in consumer_source, f"missing frame control {original!r}")
                client.write_text(consumer_source.replace(original, replacement, 1), encoding="utf-8")
                _fmt(client)
                relock()
                status, output, error = _parser_command(build_command)
                ensure(status == 1 and not output and diagnostic in error, error)
                ensure(bundle.read_bytes() == checked, "invalid frame client replaced the checked bundle")

            client.write_text(consumer_source, encoding="utf-8")
            _fmt(client)
            relock()
            lib.write_text(provider_source.replace("Extent + Extent", "Extent + 1"), encoding="utf-8")
            status, output, error = _parser_command(build_command)
            ensure(status == 1 and not output and "stale" in error, error)
            relock()
            status, output, error = _parser_command(build_command)
            ensure(status == 1 and not output and "declared dependent type" in error, error)
            ensure(bundle.read_bytes() == checked, "invalid frame dependency replaced the checked bundle")

        rocq_cache.check_kernel(workspace, kernel_units)


def _locked_polymorphic_indexed_record() -> None:
    provider = """module FrameProvider;
public record Frame<T>(Nat Extent, Vec<T, (Extent + Extent)> Samples);
public definition Frame<t> Keep(Type t @ NatExact(0), Frame<t> frame @ NatExact(1)) => frame;
"""
    consumer = """module FrameClient;
import FrameProvider as Provider;
public definition Provider.Frame<A> Build<A>(Nat n @ NatExact(1), Vec<A, (n + n)> samples @ NatExact(1)) =>
    Provider.Keep(type A, Provider.Frame<A>(n, Samples: samples));
public definition (Nat, Vec<A, (frame.Extent + frame.Extent)>) Read<A>(Provider.Frame<A> frame @ NatExact(1)) =>
    match (frame) as whole : (Nat, Vec<A, (whole.Extent + whole.Extent)>) {
        Provider.Frame(Extent: extent, Samples: payload) => (extent, payload),
    };
public definition (Nat, Vec<A, (frame.Extent + frame.Extent)>) ReadInferred<A>(
    Provider.Frame<A> frame @ NatExact(1, 2)) =>
    match (frame) {
        Provider.Frame(Extent: extent, Samples: payload) => (extent, payload),
    };
public definition (Nat, Vec<A, (frame.Extent + frame.Extent)>) ReadLet<A>(Provider.Frame<A> frame @ NatExact(1)) =>
    let Provider.Frame(Extent: extent, Samples: payload) = frame in (extent, payload);
public definition Provider.Frame<A> CopyNested<A>(Provider.Frame<A> frame @ NatExact(1)) =>
    let repacked @ NatExact(1) = (let Provider.Frame(Extent: extent, Samples: payload) = frame in
        Provider.Frame<A>(extent, Samples: payload))
    in repacked;
public definition Provider.Frame<A> CopyNestedMatch<A>(Provider.Frame<A> frame @ NatExact(1, 0)) =>
    let repacked @ NatExact(1) = match (Provider.Keep(type A, frame)) {
        Provider.Frame(Extent: extent, Samples: payload) => Provider.Frame<A>(extent, Samples: payload),
    } in repacked;
public Provider.Frame<Nat> CopyLet(Provider.Frame<Nat> frame @ NatExact(1))
{
    let Provider.Frame(Extent: extent, Samples: payload) = Provider.Keep(type Nat, frame);
    return Provider.Frame<Nat>(extent, Samples: payload);
}
"""
    located = re.compile(r"^build-package:[1-9]\d*:[1-9]\d*: \w+: module 'FrameClient':", re.MULTILINE)
    with tempfile.TemporaryDirectory(prefix="holdfast-polymorphic-indexed-record-") as temporary:
        workspace = Path(temporary)
        lib = _write(workspace, "library", "v1", {}, "FrameProvider") / "module.hf"
        client = _write(workspace, "main", "v1", {"library": "v1"}, "FrameClient") / "module.hf"
        lock = workspace / "holdfast.lock.json"
        bundle = workspace / "checked.json"
        lock_command = ["lock-package", str(workspace), "main", "v1", "--output", str(lock)]
        build_command = ["build-package", str(workspace), str(lock), "--output", str(bundle)]

        def relock() -> None:
            _fmt(client)
            status, _, error = _parser_command(lock_command)
            ensure(status == 0, error)

        kernel_units: list[str] = []
        for domain, allowance in (("NatExact", 1), ("NatBound", 2)):
            provider_source = provider.replace("NatExact(1)", f"{domain}({allowance})").replace("NatExact", domain)
            composed_allowance = allowance * allowance
            consumer_source = (
                consumer.replace("NatExact(1, 0)", f"{domain}({composed_allowance}, 0)")
                .replace("NatExact(1)", f"{domain}({allowance})")
                .replace("NatExact", domain)
            )
            lib.write_text(provider_source, encoding="utf-8")
            client.write_text(consumer_source, encoding="utf-8")
            relock()
            status, _, error = _parser_command(build_command)
            ensure(status == 0, error)
            checked = bundle.read_bytes()
            modules = json.loads(checked)["modules"]
            emitted = str(modules["FrameClient"])
            ensure(f"Graded replay Keep {domain}: SHA256" in str(modules["FrameProvider"])
                   and all(f"Graded replay {name} {domain}: SHA256" in emitted for name in (
                       "Build", "Read", "ReadInferred", "ReadLet", "CopyNested", "CopyNestedMatch", "CopyLet",
                   )),
                   "locked polymorphic record build omitted provider or caller replay")

            [module_name] = re.findall(r"^Module (HoldFastPackage_\S+)\.", emitted, re.MULTILINE)
            [build] = re.findall(r"^Definition (\S+_Build) :", emitted, re.MULTILINE)
            [read] = re.findall(r"^Definition (\S+_Read) :", emitted, re.MULTILINE)
            [read_inferred] = re.findall(r"^Definition (\S+_ReadInferred) :", emitted, re.MULTILINE)
            [read_let] = re.findall(r"^Definition (\S+_ReadLet) :", emitted, re.MULTILINE)
            [copy_nested] = re.findall(r"^Definition (\S+_CopyNested) :", emitted, re.MULTILINE)
            [copy_nested_match] = re.findall(r"^Definition (\S+_CopyNestedMatch) :", emitted, re.MULTILINE)
            [copy_let] = re.findall(r"^Definition (\S+_CopyLet) :", emitted, re.MULTILINE)
            frame = f"({build} A n samples)"
            proof, _ = rocq_cache.use_cached_prelude(emitted + f"""
Import {module_name}.
Theorem polymorphic_frame_round_trip :
  forall (A : Type) n (samples : @holdfast_Vec A (n + n)),
    {read} A {frame} = (n, samples) /\\ {read_inferred} A {frame} = (n, samples) /\\
    {read_let} A {frame} = (n, samples) /\\
    {read_let} A ({copy_nested} A {frame}) = (n, samples) /\\
    {read_inferred} A ({copy_nested_match} A {frame}) = (n, samples).
Proof. repeat split; reflexivity. Qed.
Theorem frame_copy_round_trip : forall n (samples : @holdfast_Vec nat (n + n)),
  {read_let} nat ({copy_let} ({build} nat n samples)) = (n, samples).
Proof. reflexivity. Qed.
Print Assumptions polymorphic_frame_round_trip.
Print Assumptions frame_copy_round_trip.
""", workspace)
            unit = f"PolymorphicFrame{domain}"
            (workspace / f"{unit}.v").write_text(proof, encoding="utf-8")
            replay = subprocess.run([*proofenv.rocq_command(), "-q", f"{unit}.v"], cwd=workspace,
                                    capture_output=True, text=True, encoding="utf-8", check=True, timeout=30)
            solver_ledger.audit(replay.stdout, 2, unit, ())
            kernel_units.append(unit)

            for original, replacement, diagnostic in (
                ("Provider.Frame<A>(n, Samples: samples)", "Provider.Frame<Nat>(n, Samples: samples)", "declared dependent type"),
                ("Provider.Frame<A>(n, Samples: samples)", "Provider.Frame(n, Samples: samples)", "requires one explicit element type"),
                ("(n, Samples: samples)", "(n, Extent: samples)", "expected argument label 'Samples', got 'Extent'"),
                ("(n, Samples: samples)", "(Extent: n, samples)", "positional arguments cannot follow a named argument"),
                ("(Extent: extent, Samples: payload)", "(Samples: extent, Extent: payload)",
                 "expected pattern field label 'Extent', got 'Samples'"),
                ("(Extent: extent, Samples: payload)", "(Extent: extent, payload)",
                 "positional pattern arguments cannot follow a labeled pattern argument"),
                (f"frame @ {domain}({allowance})", f"frame @ {domain}(0)", "computation demand"),
                (f"frame @ {domain}(1, 2)", f"frame @ {domain}(1, 1)", "type-use demand"),
                (f"frame @ {domain}({composed_allowance}, 0)", f"frame @ {domain}({composed_allowance - 1}, 0)",
                 "computation demand"),
                (f"ReadLet<A>(Provider.Frame<A> frame @ {domain}({allowance}))",
                 f"ReadLet<A>(Provider.Frame<A> frame @ {domain}({allowance}, 0))", "type-use demand"),
                ("let Provider.Frame(Extent: extent, Samples: payload) = frame",
                 "let Provider.Frame(Extent: extent, Extent: payload) = frame",
                 "expected pattern field label 'Samples', got 'Extent'"),
            ):
                ensure(original in consumer_source, f"missing polymorphic frame control {original!r}")
                client.write_text(consumer_source.replace(original, replacement, 1), encoding="utf-8")
                relock()
                status, output, error = _parser_command(build_command)
                ensure(status == 1 and not output and located.search(error) is not None and diagnostic in error, error)
                ensure(bundle.read_bytes() == checked, "invalid polymorphic frame client replaced the checked bundle")

            client.write_text(consumer_source, encoding="utf-8")
            relock()
            lib.write_text(provider_source.replace("Extent + Extent", "Extent + 1"), encoding="utf-8")
            status, output, error = _parser_command(build_command)
            ensure(status == 1 and not output and "stale" in error, error)
            relock()
            status, output, error = _parser_command(build_command)
            ensure(status == 1 and not output and located.search(error) is not None
                   and "declared dependent type" in error, error)
            ensure(bundle.read_bytes() == checked, "invalid polymorphic frame provider replaced the checked bundle")

            lib.write_text(provider_source.replace("> Samples", "> Payload"), encoding="utf-8")
            relock()
            status, output, error = _parser_command(build_command)
            ensure(status == 1 and not output and located.search(error) is not None
                   and "expected argument label 'Payload', got 'Samples'" in error, error)
            ensure(bundle.read_bytes() == checked, "incompatible provider field rename replaced the checked bundle")

        rocq_cache.check_kernel(workspace, kernel_units)


def _locked_indexed_record_projection() -> None:
    provider = """module SampleProvider;
public record Frame(Nat Extent, Vec<Nat, (Extent + Extent)> Samples);
public definition Frame Keep(Frame frame @ NatExact(1)) => frame;
"""
    consumer = """module SampleClient;
import SampleProvider as Provider;
public definition Provider.Frame Build(Nat n @ NatExact(1), Vec<Nat, (n + n)> samples @ NatExact(1)) =>
    Provider.Frame(n, Samples: samples);
public definition Nat ReadConstructed(Nat n @ NatExact(1), Vec<Nat, (n + n)> samples @ NatExact(1)) =>
    Provider.Frame(n, Samples: samples).Extent;
public definition Nat ReadConstructedPlus(Nat n @ NatExact(1), Vec<Nat, (n + n)> samples @ NatExact(1)) =>
    1 + (Provider.Frame(n, Samples: samples).Extent + 2);
public definition Nat ReadLocal(Provider.Frame frame @ NatExact(1)) => frame.Extent;
public definition Nat ReadPacked(Provider.Frame frame @ NatExact(1)) => Provider.Keep(frame).Extent;
public definition Nat ReadCallback(Fn(Provider.Frame input @ NatExact(1)) -> Provider.Frame keep @ NatExact(1),
    Provider.Frame frame @ NatExact(1)) => keep(frame).Extent;
public definition Nat ReadThroughCallback(Provider.Frame frame @ NatExact(1)) => ReadCallback(Provider.Keep, frame);
public definition Fn(Vec<Nat, (frame.Extent + frame.Extent)> values @ NatExact(1)) -> Vec<Nat, (frame.Extent + frame.Extent)>
    KeepShape(Provider.Frame frame @ NatExact(0, 4)) =>
    (Vec<Nat, (frame.Extent + frame.Extent)> values @ NatExact(1)) => values;
"""
    with tempfile.TemporaryDirectory(prefix="holdfast-indexed-record-projection-") as temporary:
        workspace = Path(temporary)
        lib = _write(workspace, "library", "v1", {}, "SampleProvider") / "module.hf"
        client = _write(workspace, "main", "v1", {"library": "v1"}, "SampleClient") / "module.hf"
        lock = workspace / "holdfast.lock.json"
        bundle = workspace / "checked.json"
        lock_command = ["lock-package", str(workspace), "main", "v1", "--output", str(lock)]
        build_command = ["build-package", str(workspace), str(lock), "--output", str(bundle)]

        def relock() -> None:
            _fmt(client)
            status, _, error = _parser_command(lock_command)
            ensure(status == 0, error)

        kernel_units: list[str] = []
        for domain in ("NatExact", "NatBound"):
            provider_source = provider.replace("NatExact", domain)
            consumer_source = consumer.replace("NatExact", domain)
            lib.write_text(provider_source, encoding="utf-8")
            client.write_text(consumer_source, encoding="utf-8")
            relock()
            status, _, error = _parser_command(build_command)
            ensure(status == 0, error)
            checked = bundle.read_bytes()
            emitted = str(json.loads(checked)["modules"]["SampleClient"])
            names = ("Build", "ReadConstructed", "ReadConstructedPlus", "ReadLocal", "ReadPacked", "ReadCallback",
                     "ReadThroughCallback", "KeepShape")
            ensure(all(f"Graded replay {name} {domain}: SHA256" in emitted for name in names),
                   "indexed record projections lost their grade receipts")

            [module] = re.findall(r"^Module (HoldFastPackage_\S+)\.", emitted, re.MULTILINE)
            functions = {
                name: full for full, name in re.findall(r"^Definition (\S+_(\w+)) :", emitted, re.MULTILINE)
            }
            frame = f"({functions['Build']} n samples)"
            verified, _ = rocq_cache.use_cached_prelude(emitted + f"""
Import {module}.
Theorem read_record_extent : forall n (samples : @holdfast_Vec nat (n + n)),
  {functions['ReadConstructed']} n samples = n /\\
  {functions['ReadConstructedPlus']} n samples = 1 + (n + 2) /\\ {functions['ReadLocal']} {frame} = n /\\
  {functions['ReadPacked']} {frame} = n /\\
  {functions['ReadThroughCallback']} {frame} = n /\\ {functions['KeepShape']} {frame} samples = samples.
Proof. repeat split; reflexivity. Qed.
Print Assumptions read_record_extent.
""", workspace)
            unit = f"SampleProjection{domain}"
            (workspace / f"{unit}.v").write_text(verified, encoding="utf-8")
            replay = subprocess.run([*proofenv.rocq_command(), "-q", f"{unit}.v"], cwd=workspace,
                                    capture_output=True, text=True, encoding="utf-8", check=True, timeout=30)
            solver_ledger.audit(replay.stdout, 1, unit, ())
            kernel_units.append(unit)

            for original, replacement, diagnostic in (
                (f"samples @ {domain}(1)) =>\n    Provider.Frame(n, Samples: samples).Extent",
                 f"samples @ {domain}(0)) =>\n    Provider.Frame(n, Samples: samples).Extent", "computation demand"),
                (f"samples @ {domain}(1)) =>\n    1 + (Provider.Frame(n, Samples: samples).Extent + 2)",
                 f"samples @ {domain}(0)) =>\n    1 + (Provider.Frame(n, Samples: samples).Extent + 2)",
                 "computation demand"),
                (f"frame @ {domain}(0, 4)", f"frame @ {domain}(0, 3)", "type-use demand"),
            ):
                client.write_text(consumer_source.replace(original, replacement, 1), encoding="utf-8")
                relock()
                status, output, error = _parser_command(build_command)
                ensure(status == 1 and not output and diagnostic in error, error)
                ensure(bundle.read_bytes() == checked, "invalid indexed projection replaced the checked bundle")

            client.write_text(consumer_source, encoding="utf-8")
            relock()
            lib.write_text(provider_source.replace("Extent", "Width"), encoding="utf-8")
            status, output, error = _parser_command(build_command)
            ensure(status == 1 and not output and "stale" in error, error)
            relock()
            status, output, error = _parser_command(build_command)
            ensure(status == 1 and not output and "unknown field 'Extent'" in error, error)
            ensure(bundle.read_bytes() == checked, "renamed field replaced the checked bundle")

        rocq_cache.check_kernel(workspace, kernel_units)


def _locked_graded_box_import() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-graded-box-import-") as temporary:
        workspace = Path(temporary)
        lib = _write(workspace, "library", "v1", {}, "BoxProvider") / "module.hf"
        client = _write(workspace, "main", "v1", {"library": "v1"}, "BoxClient") / "module.hf"
        provider = ("module BoxProvider;\n"
                    "public record Box<T, grade q : NatExact>(T Value @ q);\n"
                    "public definition Box<Nat, 2> Pack(Nat n @ NatExact(2)) => Box<Nat, 2>(n);\n"
                    "public definition Nat Unpack(Box<Nat, 2> packed @ NatExact(1)) =>\n"
                    "    match (packed) as whole : Nat { Box(x) => x + x, };\n")
        consumer = ("module BoxClient;\nimport BoxProvider { Box, Pack, Unpack };\n"
                    "public definition Nat RoundTrip(Nat n @ NatExact(2)) => Unpack(Pack(n));\n"
                    "public definition Nat Forward(Box<Nat, 2> b @ NatExact(1)) => Unpack(b);\n")
        lock = workspace / "holdfast.lock.json"
        bundle = workspace / "checked.json"
        lock_command = ["lock-package", str(workspace), "main", "v1", "--output", str(lock)]
        build_command = ["build-package", str(workspace), str(lock), "--output", str(bundle)]

        def relock() -> None:
            if client.is_file():
                _fmt(client)
            status, _, error = _parser_command(lock_command)
            ensure(status == 0, error)

        lib.write_text(provider, encoding="utf-8")
        client.write_text(consumer, encoding="utf-8")
        relock()
        status, _, error = _parser_command(build_command)
        ensure(status == 0, error)
        checked = bundle.read_bytes()
        emitted = json.loads(checked)["modules"]
        client_v = str(emitted["BoxClient"])
        ensure("Graded replay RoundTrip NatExact: SHA256" in client_v
               and "Graded replay Forward NatExact: SHA256" in client_v,
               "locked graded box build lost its grade receipt")

        proof_dir = Path(temporary) / "rocq"
        proof_dir.mkdir()
        [module_name] = re.findall(r"^Module (HoldFastPackage_\S+)\.", client_v, re.MULTILINE)
        [round_trip] = re.findall(r"^Definition (\S+_RoundTrip) :", client_v, re.MULTILINE)
        box_verify, _ = rocq_cache.use_cached_prelude(
            client_v + f"""
Import {module_name}.
Theorem round_trip_doubles : forall n, {round_trip} n = n + n.
Proof. reflexivity. Qed.
Print Assumptions round_trip_doubles.
""",
            proof_dir,
        )
        (proof_dir / "BoxVerify.v").write_text(box_verify, encoding="utf-8")
        replay = subprocess.run([*proofenv.rocq_command(), "-q", "BoxVerify.v"], cwd=proof_dir,
                                capture_output=True, text=True, encoding="utf-8", check=True, timeout=30)
        solver_ledger.audit(replay.stdout, 1, "BoxClient", ())

        client.write_text("module BoxClient;\nimport BoxProvider { Box, Pack, Unpack };\n"
                          "public definition Nat Unchecked(Nat n) => Unpack(Pack(n));\n",
                          encoding="utf-8")
        relock()
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "uses a graded Box interface and requires a checked caller" in error, error)

        client.write_text("module BoxClient;\nimport BoxProvider { Box, Pack, Unpack };\n"
                          "public definition Nat WrongGrade(Box<Nat, 3> b @ NatExact(1)) => Unpack(b);\n",
                          encoding="utf-8")
        relock()
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "exact computation demand" in error, error)
        ensure(bundle.read_bytes() == checked, "invalid box import changed the retained bundle")

        client.write_text(consumer, encoding="utf-8")
        lib.write_text(provider.replace("NatExact", "NatBound"), encoding="utf-8")
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "stale" in error, error)
        relock()
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "requires the NatBound grade domain" in error, error)
        ensure(bundle.read_bytes() == checked, "box domain mismatch changed the retained bundle")


def _locked_box_declaration_domain() -> None:
    with tempfile.TemporaryDirectory(prefix="holdfast-graded-box-domain-") as temporary:
        workspace = Path(temporary)
        lib = _write(workspace, "library", "v1", {}, "BoxProvider") / "module.hf"
        client = _write(workspace, "main", "v1", {"library": "v1"}, "BoxClient") / "module.hf"
        provider = "module BoxProvider;\npublic record Box<T, grade q : NatExact>(T Value @ q);\n"
        consumer = """module BoxClient;
import BoxProvider { Box as PackageBox };
/// Doubles the value received from the imported box.
public definition Nat Twice(Nat input @ NatExact(2)) =>
    match (PackageBox<Nat, 2>(input)) as whole : Nat { PackageBox(value) => value + value, };
"""
        lock = workspace / "holdfast.lock.json"
        bundle = workspace / "checked.json"
        lock_command = ["lock-package", str(workspace), "main", "v1", "--output", str(lock)]
        build_command = ["build-package", str(workspace), str(lock), "--output", str(bundle)]

        def relock() -> None:
            status, _, error = _parser_command(lock_command)
            ensure(status == 0, error)

        def receipt() -> str:
            status, _, error = _parser_command(build_command)
            ensure(status == 0, error)
            emitted = str(json.loads(bundle.read_bytes())["modules"]["BoxClient"])
            return next(line for line in emitted.splitlines() if "Graded replay Twice" in line)

        lib.write_text(provider, encoding="utf-8")
        client.write_text(consumer, encoding="utf-8")
        _fmt(client)
        relock()
        original_receipt = receipt()

        lib.write_text(provider + "\n", encoding="utf-8")
        relock()
        changed_receipt = receipt()
        checked = bundle.read_bytes()

        lib.write_text(provider.replace("NatExact", "NatBound"), encoding="utf-8")
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "stale" in error, error)
        relock()
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "Box domain NatBound disagrees with NatExact" in error,
               error or "locked exact client accepted the bounded Box declaration")
        ensure(bundle.read_bytes() == checked, "incompatible Box domain replaced the checked bundle")
        ensure(original_receipt != changed_receipt, "Box provider edit reused the old grade receipt")

        client.write_text("""module BoxClient;
import BoxProvider as Provider;
record Box<T, grade q : NatExact>(T Value @ q);
/// Doubles the value received from the imported box.
public definition Nat Twice(Provider.Box<Nat, 2> packed @ NatBound(2)) =>
    match (packed) as whole : Nat { Provider.Box(value) => value + value, };
public definition Nat Read(Nat n @ NatBound(1)) => Provider.Box<Nat, 1>(n).Value;
public definition Fn(Vec<Nat, (Provider.Box<Nat, 1>(n).Value)> values @ NatBound(1))
    -> Vec<Nat, (Provider.Box<Nat, 1>(n).Value)>
Specialize(Nat n @ NatBound(0)) =>
    (Vec<Nat, (Provider.Box<Nat, 1>(n).Value)> values @ NatBound(1)) => values;
""", encoding="utf-8")
        _fmt(client)
        relock()
        ensure("NatBound" in receipt(), "repaired bounded client lost its grade receipt")
        checked = bundle.read_bytes()
        emitted = str(json.loads(checked)["modules"]["BoxClient"])
        ensure("Graded replay Read NatBound: SHA256" in emitted
               and "Graded replay Specialize NatBound: SHA256" in emitted,
               "qualified Box projections lost their computation or type-use replay")
        [read_fn] = re.findall(r"^Definition (\S+_Read) :", emitted, re.MULTILINE)
        [specialize_fn] = re.findall(r"^Definition (\S+_Specialize) :", emitted, re.MULTILINE)
        [module] = re.findall(r"^Module (HoldFastPackage_\S+)\.", emitted, re.MULTILINE)
        verification, _ = rocq_cache.use_cached_prelude(emitted + f"""
Import {module}.
Theorem qualified_box_value : forall n : nat, {read_fn} n = n.
Proof. reflexivity. Qed.
Theorem qualified_box_index : forall (n : nat) (values : @holdfast_Vec nat n),
  {specialize_fn} n values = values.
Proof. reflexivity. Qed.
Print Assumptions qualified_box_value.
Print Assumptions qualified_box_index.
""", workspace)
        (workspace / "BoxProjection.v").write_text(verification, encoding="utf-8")
        replay = subprocess.run([*proofenv.rocq_command(), "-q", "BoxProjection.v"], cwd=workspace,
                                capture_output=True, text=True, encoding="utf-8", check=True, timeout=30)
        solver_ledger.audit(replay.stdout, 2, "qualified Box projection", ())

        source = client.read_text(encoding="utf-8")
        client.write_text(source.replace("Read(Nat n @ NatBound(1))", "Read(Nat n @ NatBound(0))"),
                          encoding="utf-8")
        relock()
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "computation demand" in error, error)
        ensure(bundle.read_bytes() == checked, "invalid qualified Box projection replaced the bundle")

        before, after = source.rsplit("(n).Value", 1)
        client.write_text(before + "(n + 1).Value" + after, encoding="utf-8")
        _fmt(client)
        relock()
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "declared dependent type" in error, error)
        ensure(bundle.read_bytes() == checked, "wrong qualified Box index replaced the bundle")


def _locked_box_result_projection() -> None:
    provider = """module BoxProvider;
public record Box<T, grade q : NatExact>(T Value @ q);
public definition Box<Nat, 1> Pack(Nat n @ NatExact(1)) => Box<Nat, 1>(n + 1);
"""
    consumer = """module BoxClient;
import BoxProvider as Provider;
union Offset {
    Plain(Nat value);
    Shifted(Nat value);
}
public definition Offset ChooseOffset(bool shifted @ NatExact(1), Nat n @ NatExact(1)) =>
    if (shifted) Shifted(n) else Plain(n);
public definition Nat ReadPacked(Nat n @ NatExact(1)) => Provider.Pack(n).Value;
public definition Nat ReadCallback(Fn(Nat x @ NatExact(1)) -> Provider.Box<Nat, 1> pack @ NatExact(1),
    Nat n @ NatExact(1)) => pack(n).Value;
public definition Nat ReadThroughCallback(Nat n @ NatExact(1)) => ReadCallback(Provider.Pack, n);
public definition (Nat, Fn(Vec<Nat, (packed.Value)> data @ NatExact(1)) -> Vec<Nat, (packed.Value)>)
    ReadMatch(Provider.Box<Nat, 1> packed @ NatExact(1, 2)) =>
    match (packed) {
        Provider.Box(value) => (value,
            (Vec<Nat, (Provider.Box<Nat, 1>(value).Value)> data @ NatExact(1)) => data),
    };
public definition (Nat, Fn(Vec<Nat, (packed.Value)> data @ NatExact(1)) -> Vec<Nat, (packed.Value)>)
    ReadLet(Provider.Box<Nat, 1> packed @ NatExact(1, 2)) =>
    let Provider.Box(value) = packed in (value, (data @ NatExact(1)) => data);
public definition (Nat,
    Fn(Vec<Nat, (match (offset) { Plain(n) => packed.Value + n, Shifted(n) => packed.Value + n + 1, })>
        data @ NatExact(1)) ->
    Vec<Nat, (match (offset) { Plain(n) => packed.Value + n, Shifted(n) => packed.Value + n + 1, })>)
    ReadOffset(Provider.Box<Nat, 1> packed @ NatExact(1, 2), Offset offset @ NatExact(0, 2)) =>
    match (packed) {
        Provider.Box(value) => (value, (data @ NatExact(1)) => data),
    };
public definition (Nat, bool) ReadComputed(Nat n @ NatExact(1)) =>
    let result @ NatExact(1, 0) = match (Provider.Pack(n)) {
        Provider.Box(value) => (value, true),
    } in result;
public definition (Nat, bool) ReadComputedLet(Nat n @ NatExact(1), bool flag @ NatExact(1, 0)) =>
    let result @ NatExact(1, 0) = (let Provider.Box(value) = Provider.Pack(n) in (value, flag)) in result;
"""
    with tempfile.TemporaryDirectory(prefix="holdfast-box-result-projection-") as temporary:
        workspace = Path(temporary)
        lib = _write(workspace, "library", "v1", {}, "BoxProvider") / "module.hf"
        client = _write(workspace, "main", "v1", {"library": "v1"}, "BoxClient") / "module.hf"
        lock = workspace / "holdfast.lock.json"
        bundle = workspace / "checked.json"
        lock_command = ["lock-package", str(workspace), "main", "v1", "--output", str(lock)]
        build_command = ["build-package", str(workspace), str(lock), "--output", str(bundle)]

        def relock() -> None:
            _fmt(client)
            status, _, error = _parser_command(lock_command)
            ensure(status == 0, error)

        kernel_units: list[str] = []
        for domain, allowance in (("NatExact", 1), ("NatBound", 2)):
            annotation = f"{domain}({allowance})"
            box_type = f"Box<Nat, {allowance}>"
            provider_source = provider.replace("NatExact(1)", annotation).replace("NatExact", domain).replace(
                "Box<Nat, 1>", box_type,
            )
            consumer_source = (
                consumer.replace("NatExact(1)", annotation)
                .replace("NatExact", domain)
                .replace("Box<Nat, 1>", box_type)
            )
            lib.write_text(provider_source, encoding="utf-8")
            client.write_text(consumer_source, encoding="utf-8")
            relock()
            status, _, error = _parser_command(build_command)
            ensure(status == 0, error)
            checked = bundle.read_bytes()
            emitted = str(json.loads(checked)["modules"]["BoxClient"])
            ensure(all(f"Graded replay {name} {domain}: SHA256" in emitted for name in (
                "ReadPacked", "ReadCallback", "ReadThroughCallback", "ReadMatch", "ReadLet", "ReadOffset",
                "ReadComputed", "ReadComputedLet",
            )), "boxed callable projection or elimination lost its graded replay")

            [module] = re.findall(r"^Module (HoldFastPackage_\S+)\.", emitted, re.MULTILINE)
            [read] = re.findall(r"^Definition (\S+_ReadPacked) :", emitted, re.MULTILINE)
            [read_callback] = re.findall(r"^Definition (\S+_ReadThroughCallback) :", emitted, re.MULTILINE)
            [read_match] = re.findall(r"^Definition (\S+_ReadMatch) :", emitted, re.MULTILINE)
            [read_let] = re.findall(r"^Definition (\S+_ReadLet) :", emitted, re.MULTILINE)
            [read_offset] = re.findall(r"^Definition (\S+_ReadOffset) :", emitted, re.MULTILINE)
            [offset] = re.findall(r"^Definition (\S+_ChooseOffset) :", emitted, re.MULTILINE)
            [read_computed] = re.findall(r"^Definition (\S+_ReadComputed) :", emitted, re.MULTILINE)
            [read_computed_let] = re.findall(r"^Definition (\S+_ReadComputedLet) :", emitted, re.MULTILINE)
            [pack] = re.findall(r"^Definition (\S+_Pack) :", emitted, re.MULTILINE)
            verified, _ = rocq_cache.use_cached_prelude(emitted + f"""
Import {module}.
Theorem read_box_results : forall n : nat, {read} n = n + 1 /\\ {read_callback} n = n + 1.
Proof. split; reflexivity. Qed.
Theorem open_box_results : forall n (data : @holdfast_Vec nat (n + 1)) flag,
  fst ({read_match} ({pack} n)) = n + 1 /\\
  snd ({read_match} ({pack} n)) data = data /\\
  fst ({read_let} ({pack} n)) = n + 1 /\\
  snd ({read_let} ({pack} n)) data = data /\\
  {read_computed} n = (n + 1, true) /\\
  {read_computed_let} n flag = (n + 1, flag).
Proof. repeat split; reflexivity. Qed.
Theorem open_box_offset : forall n m (plain : @holdfast_Vec nat (n + 1 + m))
                                    (shifted : @holdfast_Vec nat (n + 1 + m + 1)),
  fst ({read_offset} ({pack} n) ({offset} false m)) = n + 1 /\\
  snd ({read_offset} ({pack} n) ({offset} false m)) plain = plain /\\
  snd ({read_offset} ({pack} n) ({offset} true m)) shifted = shifted.
Proof. repeat split; reflexivity. Qed.
Print Assumptions read_box_results.
Print Assumptions open_box_results.
Print Assumptions open_box_offset.
""", workspace)
            unit = f"BoxProjection{domain}"
            (workspace / f"{unit}.v").write_text(verified, encoding="utf-8")
            replay = subprocess.run([*proofenv.rocq_command(), "-q", f"{unit}.v"], cwd=workspace,
                                    capture_output=True, text=True, encoding="utf-8", check=True, timeout=30)
            solver_ledger.audit(replay.stdout, 3, unit, ())
            kernel_units.append(unit)

            client.write_text(consumer_source.replace(
                f"ReadPacked(Nat n @ {annotation})", f"ReadPacked(Nat n @ {domain}(0))",
            ), encoding="utf-8")
            relock()
            status, output, error = _parser_command(build_command)
            ensure(status == 1 and not output and "computation demand" in error, error)
            ensure(bundle.read_bytes() == checked, "undergraded box projection replaced the checked bundle")

            client.write_text(consumer_source.replace(
                f"ReadMatch(Provider.{box_type} packed @ {domain}(1, 2))",
                f"ReadMatch(Provider.{box_type} packed @ {domain}(1, 1))",
            ), encoding="utf-8")
            relock()
            status, output, error = _parser_command(build_command)
            ensure(status == 1 and not output and "type-use demand" in error
                   and re.search(r"^build-package:[1-9]\d*:[1-9]\d*: grade: module 'BoxClient':", error) is not None, error)
            ensure(bundle.read_bytes() == checked, "undergraded box elimination replaced the checked bundle")

            original = f"ReadOffset(Provider.{box_type} packed @ {domain}(1, 2)"
            ensure(original in consumer_source, "missing box offset grade control")
            client.write_text(consumer_source.replace(original, original.replace("(1, 2)", "(1, 1)")),
                              encoding="utf-8")
            relock()
            status, output, error = _parser_command(build_command)
            ensure(status == 1 and not output and "binder 'packed' fails" in error and "type-use demand" in error, error)
            ensure(bundle.read_bytes() == checked, "undergraded box offset replaced the checked bundle")

            client.write_text(consumer_source, encoding="utf-8")
            relock()
            lib.write_text(provider_source.replace(box_type, "Box<Nat, 0>").replace(
                f"Nat n @ {annotation}", f"Nat n @ {domain}(0)",
            ), encoding="utf-8")
            status, output, error = _parser_command(build_command)
            ensure(status == 1 and not output and "stale" in error, error)
            relock()
            status, output, error = _parser_command(build_command)
            ensure(status == 1 and not output and "binder 'Value' fails" in error
                   and "computation demand (expected 0, got 1)" in error, error)
            ensure(bundle.read_bytes() == checked, "changed box allowance replaced the checked bundle")

        rocq_cache.check_kernel(workspace, kernel_units)


def _locked_sum_callback_elimination() -> None:
    provider = """module SampleProvider;
public record Box<T, grade q : NatExact>(T Value @ q);
public definition Nat Bump(Nat value @ NatExact(1)) => value + 1;
"""
    consumer = """module SampleClient;
import SampleProvider as Provider;
union Reading {
    AsIs(Nat value);
    Bumped(Nat value);
}
definition Reading Select(bool bump @ NatExact(1), Nat value @ NatExact(1)) =>
    if (bump) Bumped(value) else AsIs(value);
public definition (Nat, Vec<Nat, n>) Route(Nat n @ NatExact(0), Vec<Nat, n> samples @ NatExact(1),
    bool bump @ NatExact(1), Nat value @ NatExact(1)) =>
    let apply @ NatExact(1, 0) = match (Select(bump, value)) {
        AsIs(x) => (Vec<Nat, n> data @ NatExact(1)) => (x, data),
        Bumped(x) => (data @ NatExact(1)) => (Provider.Bump(x), data),
    } in apply(data: samples);
public definition (Nat, Fn(Vec<Nat, (match (reading) { AsIs(x) => x, Bumped(x) => x + 1, })> data @ NatExact(1)) ->
    Vec<Nat, (match (reading) { AsIs(x) => x, Bumped(x) => x + 1, })>) Open(Reading reading @ NatExact(1, 2)) =>
    match (reading) as whole : (Nat, Fn(Vec<Nat, (match (whole) { AsIs(x) => x, Bumped(x) => x + 1, })> data @ NatExact(1)) ->
        Vec<Nat, (match (whole) { AsIs(x) => x, Bumped(x) => x + 1, })>) {
        AsIs(x) => (x, (data @ NatExact(1)) => data),
        Bumped(x) => (Provider.Bump(x), (data @ NatExact(1)) => data),
    };
public definition (Nat, Fn(Vec<Nat, (match (reading) { Bumped(x) => x + 1, AsIs(x) => x, })> data @ NatExact(1)) ->
    Vec<Nat, (match (reading) { Bumped(x) => x + 1, AsIs(x) => x, })>) OpenInferred(Reading reading @ NatExact(1, 2)) =>
    match (reading) {
        Bumped(x) => (Provider.Bump(x), (data @ NatExact(1)) => data),
        AsIs(x) => (x, (data @ NatExact(1)) => data),
    };
"""
    for subject in ("reading", "whole"):
        consumer = consumer.replace(
            f"match ({subject}) {{ AsIs(x) => x, Bumped(x) => x + 1, }}",
            f"""match ({subject}) {{
    AsIs(x) => match ({subject}) {{ AsIs(y) => x, Bumped(y) => x, }},
    Bumped(x) => match ({subject}) {{ AsIs(y) => x + 1, Bumped(y) => x + 1, }},
}}""",
        )
    consumer = consumer.replace("Open(Reading reading @ NatExact(1, 2))", "Open(Reading reading @ NatExact(1, 4))")
    with tempfile.TemporaryDirectory(prefix="holdfast-graded-sum-callback-") as temporary:
        workspace = Path(temporary)
        lib = _write(workspace, "library", "v1", {}, "SampleProvider") / "module.hf"
        client = _write(workspace, "main", "v1", {"library": "v1"}, "SampleClient") / "module.hf"
        lock = workspace / "holdfast.lock.json"
        bundle = workspace / "checked.json"
        lock_command = ["lock-package", str(workspace), "main", "v1", "--output", str(lock)]
        build_command = ["build-package", str(workspace), str(lock), "--output", str(bundle)]

        def relock() -> None:
            _fmt(client)
            status, _, error = _parser_command(lock_command)
            ensure(status == 0, error)

        kernel_units: list[str] = []
        for domain in ("NatExact", "NatBound"):
            provider_source = provider.replace("NatExact", domain)
            consumer_source = consumer.replace("NatExact", domain)
            lib.write_text(provider_source, encoding="utf-8")
            client.write_text(consumer_source, encoding="utf-8")
            relock()
            status, _, error = _parser_command(build_command)
            ensure(status == 0, error)
            checked = bundle.read_bytes()
            emitted = str(json.loads(checked)["modules"]["SampleClient"])
            ensure(all(f"Graded replay {name} {domain}: SHA256" in emitted for name in ("Open", "OpenInferred", "Route")),
                   "sum callback lost its grade receipt")
            [module] = re.findall(r"^Module (HoldFastPackage_\S+)\.", emitted, re.MULTILINE)
            [route] = re.findall(r"^Definition (\S+_Route) :", emitted, re.MULTILINE)
            [open_reading] = re.findall(r"^Definition (\S+_Open) :", emitted, re.MULTILINE)
            [open_inferred] = re.findall(r"^Definition (\S+_OpenInferred) :", emitted, re.MULTILINE)
            [select] = re.findall(r"^Definition (\S+_Select) :", emitted, re.MULTILINE)
            proof, _ = rocq_cache.use_cached_prelude(emitted + f"""
Import {module}.
Theorem sum_callback_routes_samples : forall n (samples : @holdfast_Vec nat n) value,
  {route} n samples false value = (value, samples) /\\
  {route} n samples true value = (value + 1, samples).
Proof. split; reflexivity. Qed.
Theorem sum_motive_specializes_callbacks : forall n (plain : @holdfast_Vec nat n) (bumped : @holdfast_Vec nat (n + 1)),
  {open_reading} ({select} false n) = (n, fun data => data) /\\
  snd ({open_reading} ({select} false n)) plain = plain /\\
  {open_reading} ({select} true n) = (n + 1, fun data => data) /\\
  snd ({open_reading} ({select} true n)) bumped = bumped /\\
  {open_inferred} ({select} false n) = {open_reading} ({select} false n) /\\
  {open_inferred} ({select} true n) = {open_reading} ({select} true n).
Proof. repeat split; reflexivity. Qed.
Print Assumptions sum_callback_routes_samples.
Print Assumptions sum_motive_specializes_callbacks.
""", workspace)
            unit = f"SumCallback{domain}"
            (workspace / f"{unit}.v").write_text(proof, encoding="utf-8")
            replay = subprocess.run([*proofenv.rocq_command(), "-q", f"{unit}.v"], cwd=workspace,
                                    capture_output=True, text=True, encoding="utf-8", check=True, timeout=30)
            solver_ledger.audit(replay.stdout, 2, unit, ())
            kernel_units.append(unit)

            for original, replacement, diagnostic in (
                (f"Nat n @ {domain}(0)", f"Nat n @ {domain}(0, 1)", "type-use demand"),
                (f"Nat value @ {domain}(1)) =>\n    let apply", f"Nat value @ {domain}(0)) =>\n    let apply", "computation demand"),
                (f"reading @ {domain}(1, 2)", f"reading @ {domain}(1, 1)", "type-use demand"),
                ("AsIs(x) => (Vec<Nat, n>", "AsIs(x) => (Vec<Nat, x>", "dependent sum elimination requires an expected result type"),
                ("AsIs(x) => (Vec<Nat, n>", "AsIs(x) => (Vec<Nat, (Provider.Box<Nat, 0>(x).Value)>",
                 "dependent sum elimination requires an expected result type"),
            ):
                ensure(original in consumer_source, f"missing sum callback control {original!r}")
                client.write_text(consumer_source.replace(original, replacement, 1), encoding="utf-8")
                relock()
                status, output, error = _parser_command(build_command)
                ensure(status == 1 and not output and diagnostic in error, error)
                ensure(bundle.read_bytes() == checked, "invalid sum callback replaced the checked bundle")

        rocq_cache.check_kernel(workspace, kernel_units)


def _check_protocol_client_behavior(
    directory: Path, name: str, gallina: str, *, refusal: Literal["computation", "dependency"] | None = None,
) -> float:
    [route_fn] = re.findall(r"^Definition (\S+_RouteTelemetry) :", gallina, re.MULTILINE)
    [header_fn] = re.findall(r"^Definition (\S+_FrameHeader) :", gallina, re.MULTILINE)
    [export_fn] = re.findall(r"^Definition (\S+_ExportFrame) :", gallina, re.MULTILINE)
    computation = "Fail " if refusal == "computation" else ""
    dependency = "Fail " if refusal == "dependency" else ""
    audits = ["telemetry_route_returns_payload", "telemetry_route_independent_of_audit_len"]
    if refusal != "computation":
        audits.append("frame_header_doubles_tag")
    if refusal != "dependency":
        audits.append("export_frame_independent_type")
    erased_theorems = [
        line.split()[1] for line in gallina.splitlines()
        if line.startswith("Theorem ") and "_erased_" in line and "_correspondence" in line
    ]
    proof = directory / f"{name}.v"
    unit_text, _ = rocq_cache.use_cached_prelude(
        gallina + f"""
Import HoldFast_TelemetryFrameRouter.
Theorem telemetry_route_returns_payload :
  forall (slots audit_len : nat)
    (payload : @holdfast_Vec nat (slots + slots))
    (audit_trail : @holdfast_Vec nat audit_len),
    {route_fn} slots audit_len payload audit_trail = payload.
Proof. reflexivity. Qed.
Theorem telemetry_route_independent_of_audit_len :
  forall (slots audit_len_a audit_len_b : nat)
    (payload : @holdfast_Vec nat (slots + slots))
    (trail_a : @holdfast_Vec nat audit_len_a)
    (trail_b : @holdfast_Vec nat audit_len_b),
    {route_fn} slots audit_len_a payload trail_a =
      {route_fn} slots audit_len_b payload trail_b /\\
    {route_fn} slots audit_len_a payload trail_a = payload.
Proof. split; reflexivity. Qed.
{computation}Definition frame_header_doubles_tag :
  forall tag : nat, {header_fn} tag = tag + tag := fun tag => eq_refl.
{dependency}Definition export_frame_independent_type :
  forall (slots audit_len : nat),
    @holdfast_Vec nat (slots + slots) -> @holdfast_Vec nat audit_len ->
    @holdfast_Vec nat (slots + slots) := {export_fn}.
""" + "".join(f"Print Assumptions {thm}.\n" for thm in [*audits, *erased_theorems]),
        directory,
    )
    proof.write_text(unit_text, encoding="utf-8")
    started = time.perf_counter()
    checked = subprocess.run([*proofenv.rocq_command(), "-q", proof.name], cwd=directory,
                             capture_output=True, text=True, encoding="utf-8", check=True, timeout=30)
    elapsed = time.perf_counter() - started
    solver_ledger.audit(checked.stdout, len(audits) + len(erased_theorems), f"{name} behavior", ())
    return elapsed


def _graded_protocol_client_comparison() -> None:
    fixture = TOOLS / "tests" / "fixtures" / "graded-protocol-client.hf"
    source = fixture.read_text(encoding="utf-8")
    grade_annotations = re.compile(r" @ NatExact\([0-9]+(?:, [0-9]+)?\)")
    baseline_text, graded_annotations = grade_annotations.subn("", source)
    baseline_annotations = len(grade_annotations.findall(baseline_text))
    ensure(graded_annotations == 21 and baseline_annotations == 0,
           f"unexpected annotation counts: graded={graded_annotations}, baseline={baseline_annotations}")

    started = time.perf_counter()
    status, output, error = _parser_command(["check-grades", str(fixture), "RouteTelemetry"])
    check_grades_elapsed = time.perf_counter() - started
    ensure(status == 0, error)
    report = json.loads(output)
    binders = report["binders"]
    demands = [(binder["name"], binder["computation"], binder["type"]) for binder in binders]
    ensure(demands == [("slots", 0, 4), ("auditLen", 0, 1), ("payload", 1, 0), ("auditTrail", 0, 0)],
           f"wrong protocol router demands: {demands}")
    slots_use = {"name": "slots", "span": binders[0]["span"], "uses": 2}
    audit_use = {"name": "auditLen", "span": binders[1]["span"], "uses": 1}
    ensure(binders[2]["annotation_type_uses"] == report["result_type_uses"] == [slots_use],
           "payload and result type lost their shared slots index")
    ensure(all(entry["name"] != "auditLen" for entry in report["result_type_uses"]),
           "result type unexpectedly depends on auditLen")
    ensure(binders[3]["annotation_type_uses"] == [audit_use],
           "auditTrail lost its independent auditLen index")
    ensure(report["dependencies"] == ["RouteSpec", "ForwardPayload"],
           f"unexpected protocol router dependencies: {report['dependencies']}")

    status, header_output, error = _parser_command(["check-grades", str(fixture), "FrameHeader"])
    ensure(status == 0, error)
    header_report = json.loads(header_output)
    header_demands = [(b["name"], b["computation"], b["type"]) for b in header_report["binders"]]
    ensure(header_demands == [("headerTag", 2, 0)] and header_report["result_type_uses"] == [],
           f"wrong FrameHeader demands: {header_report}")

    with tempfile.TemporaryDirectory(prefix="holdfast-protocol-client-") as temporary:
        directory = Path(temporary)
        baseline = directory / "TelemetryBaseline.hf"
        baseline.write_text(baseline_text, encoding="utf-8")

        timings: dict[str, float] = {"check_grades": check_grades_elapsed}
        for path, label, prefix in ((baseline, "ProtocolBaseline", "baseline"),
                                    (fixture, "ProtocolGraded", "graded")):
            started = time.perf_counter()
            status, gallina, error = _parser_command(["elaborate", str(path)])
            timings[f"{prefix}_elaborate"] = time.perf_counter() - started
            ensure(status == 0, error)
            timings[f"{prefix}_replay"] = _check_protocol_client_behavior(directory, label, gallina)
        candidate = directory / "ProtocolEdit.hf"
        # Keep the independent proof fixed across both source edits and their repairs.
        before_export, export = source.split("public definition Vec<Nat, (slots + slots)> ExportFrame(", maxsplit=1)
        dependency_edit = before_export + "public definition Vec<Nat, (slots + auditLen)> ExportFrame(" + export.replace(
            "Vec<Nat, (slots + slots)> payload", "Vec<Nat, (slots + auditLen)> payload", 1,
        )
        edits: tuple[tuple[Literal["computation", "dependency"], str, str], ...] = (
            ("computation", source.replace("headerTag + headerTag", "headerTag", 1), "exact computation demand"),
            ("dependency", dependency_edit, "exact type-use demand"),
        )
        for kind, edited_source, diagnostic in edits:
            ensure(edited_source != source, f"missing {kind} edit")
            candidate.write_text(edited_source, encoding="utf-8")
            started = time.perf_counter()
            status, output, error = _parser_command(["elaborate", str(candidate)])
            timings[f"graded_{kind}_refusal"] = time.perf_counter() - started
            ensure(status == 1 and not output and diagnostic in error, error)

            baseline.write_text(grade_annotations.sub("", edited_source), encoding="utf-8")
            started = time.perf_counter()
            status, gallina, error = _parser_command(["elaborate", str(baseline)])
            timings[f"baseline_{kind}_elaborate"] = time.perf_counter() - started
            ensure(status == 0, error)
            timings[f"baseline_{kind}_refusal"] = _check_protocol_client_behavior(
                directory, f"Protocol{kind.title()}Edit", gallina, refusal=kind,
            )

        for path, repaired_source, label in ((baseline, baseline_text, "Baseline"), (candidate, source, "Graded")):
            path.write_text(repaired_source, encoding="utf-8")
            started = time.perf_counter()
            status, gallina, error = _parser_command(["elaborate", str(path)])
            timings[f"{label}_restored_elaborate"] = time.perf_counter() - started
            ensure(status == 0, error)
            timings[f"{label}_restored_replay"] = _check_protocol_client_behavior(
                directory, f"Protocol{label}Restored", gallina,
            )
        ensure(all(math.isfinite(value) and value >= 0.0 for value in timings.values()),
               f"invalid timing measurements: {timings}")

        bad_allowance = source.replace("payload @ NatExact(1)", "payload @ NatExact(0)")
        ensure(grade_annotations.subn("", bad_allowance)[0] == baseline_text,
               "allowance edit changed the ungraded baseline")
        candidate.write_text(bad_allowance, encoding="utf-8")
        status, output, error = _parser_command(["elaborate", str(candidate)])
        ensure(status == 1 and not output and "fails exact computation demand" in error, error)

        bad_return = source.replace("ForwardPayload(slots, auditLen, payload, auditTrail)", "auditTrail")
        candidate.write_text(bad_return, encoding="utf-8")
        status, output, error = _parser_command(["elaborate", str(candidate)])
        ensure(status == 1 and not output, "returning auditTrail unexpectedly succeeded")

        # Dependency edits: result type depending on auditLen or swapping index arguments.
        bad_dep = source.replace("public definition Vec<Nat, (slots + slots)> RouteTelemetry(",
                                 "public definition Vec<Nat, (slots + auditLen)> RouteTelemetry(")
        candidate.write_text(bad_dep, encoding="utf-8")
        status, output, error = _parser_command(["elaborate", str(candidate)])
        ensure(status == 1 and not output and "declared dependent type" in error, error)
        baseline.write_text(grade_annotations.sub("", bad_dep), encoding="utf-8")
        status, output, error = _parser_command(["elaborate", str(baseline)])
        ensure(status == 1 and not output and "dependent indices are not definitionally equal" in error, error)

        swapped_dep = source.replace("ForwardPayload(slots, auditLen, payload, auditTrail)",
                                     "ForwardPayload(auditLen, slots, payload, auditTrail)")
        candidate.write_text(swapped_dep, encoding="utf-8")
        status, output, error = _parser_command(["elaborate", str(candidate)])
        ensure(status == 1 and not output, "swapped dependent index unexpectedly succeeded")

        # Locked-package rebuild & stale-lock refusal on both provider and importing client.
        workspace = directory / "workspace"
        workspace.mkdir()
        provider_path = _write(workspace, "library", "v1", {}, "TelemetryProvider") / "module.hf"
        client_path = _write(workspace, "main", "v1", {"library": "v1"}, "TelemetryClient") / "module.hf"
        provider_src = source.replace("module TelemetryFrameRouter;", "module TelemetryProvider;")
        client_src = (
            "module TelemetryClient;\n"
            "import TelemetryProvider as Router;\n"
            "public definition Vec<Nat, (slots + slots)> ClientRoute(\n"
            "    Nat slots @ NatExact(0),\n"
            "    Nat auditLen @ NatExact(0),\n"
            "    Vec<Nat, (slots + slots)> payload @ NatExact(1),\n"
            "    Vec<Nat, auditLen> auditTrail @ NatExact(0)\n"
            ") => Router.RouteTelemetry(slots, auditLen, payload, auditTrail);\n"
        )
        lock = workspace / "holdfast.lock.json"
        bundle = workspace / "checked.json"
        lock_command = ["lock-package", str(workspace), "main", "v1", "--output", str(lock)]
        build_command = ["build-package", str(workspace), str(lock), "--output", str(bundle)]

        def relock() -> None:
            _fmt(client_path)
            st, _, err = _parser_command(lock_command)
            ensure(st == 0, err)

        provider_path.write_text(provider_src, encoding="utf-8")
        client_path.write_text(client_src, encoding="utf-8")
        relock()
        status, _, error = _parser_command(build_command)
        ensure(status == 0, error)
        checked_bundle = bundle.read_bytes()
        emitted_modules = json.loads(checked_bundle)["modules"]
        ensure("Graded replay RouteTelemetry NatExact: SHA256" in str(emitted_modules["TelemetryProvider"]),
               "provider build lost RouteTelemetry grade receipt")
        client_v = str(emitted_modules["TelemetryClient"])
        ensure("Graded replay ClientRoute NatExact: SHA256" in client_v,
               "client build lost ClientRoute grade receipt")

        pkg_rocq = directory / "pkg-rocq"
        pkg_rocq.mkdir()
        [pkg_mod] = re.findall(r"^Module (HoldFastPackage_\S+)\.", client_v, re.MULTILINE)
        [client_fn] = re.findall(r"^Definition (\S+_ClientRoute) :", client_v, re.MULTILINE)
        client_verify, _ = rocq_cache.use_cached_prelude(
            client_v + f"""
Import {pkg_mod}.
Theorem client_route_independent_of_audit_len :
  forall (slots audit_len_a audit_len_b : nat)
    (payload : @holdfast_Vec nat (slots + slots))
    (trail_a : @holdfast_Vec nat audit_len_a)
    (trail_b : @holdfast_Vec nat audit_len_b),
    {client_fn} slots audit_len_a payload trail_a =
      {client_fn} slots audit_len_b payload trail_b /\\
    {client_fn} slots audit_len_a payload trail_a = payload.
Proof. split; reflexivity. Qed.
Print Assumptions client_route_independent_of_audit_len.
""",
            pkg_rocq,
        )
        (pkg_rocq / "ClientVerify.v").write_text(client_verify, encoding="utf-8")
        replay = subprocess.run([*proofenv.rocq_command(), "-q", "ClientVerify.v"], cwd=pkg_rocq,
                                capture_output=True, text=True, encoding="utf-8", check=True, timeout=30)
        solver_ledger.audit(replay.stdout, 1, "TelemetryClient", ())

        # 1. Provider computation edit: stale lock refusal, then computation demand failure.
        provider_path.write_text(provider_src.replace("payload @ NatExact(1)", "payload @ NatExact(0)"),
                                 encoding="utf-8")
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "stale" in error, error)
        relock()
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "fails exact computation demand" in error, error)
        ensure(bundle.read_bytes() == checked_bundle, "provider computation edit changed the retained bundle")

        # 2. Provider dependency edit: stale lock refusal, then declared dependent type failure.
        provider_path.write_text(provider_src, encoding="utf-8")
        relock()
        provider_path.write_text(
            provider_src.replace("public definition Vec<Nat, (slots + slots)> RouteTelemetry(",
                                 "public definition Vec<Nat, (slots + auditLen)> RouteTelemetry("),
            encoding="utf-8",
        )
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "stale" in error, error)
        relock()
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "declared dependent type" in error, error)
        ensure(bundle.read_bytes() == checked_bundle, "provider dependency edit changed the retained bundle")

        # 3. Client computation edit: stale lock refusal, then computation demand failure.
        provider_path.write_text(provider_src, encoding="utf-8")
        relock()
        client_path.write_text(client_src.replace("payload @ NatExact(1)", "payload @ NatExact(0)"),
                               encoding="utf-8")
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "stale" in error, error)
        relock()
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "fails exact computation demand" in error, error)
        ensure(bundle.read_bytes() == checked_bundle, "client computation edit changed the retained bundle")

        # 4. Client dependency edit: stale lock refusal, then declared dependent type failure.
        client_path.write_text(client_src, encoding="utf-8")
        relock()
        client_path.write_text(
            client_src.replace("public definition Vec<Nat, (slots + slots)> ClientRoute(",
                               "public definition Vec<Nat, (slots + auditLen)> ClientRoute("),
            encoding="utf-8",
        )
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "stale" in error, error)
        relock()
        status, output, error = _parser_command(build_command)
        ensure(status == 1 and not output and "declared dependent type" in error, error)
        ensure(bundle.read_bytes() == checked_bundle, "client dependency edit changed the retained bundle")


def _locked_wide_tuple() -> None:
    provider = """module TripletProvider;
public definition (Nat, Vec<Nat, n>, Nat) Build(
    Nat n @ DOMAIN(0), Nat low @ DOMAIN(1), Vec<Nat, n> values @ DOMAIN(1), Nat high @ DOMAIN(1)
) => (low, values, high);
public definition Vec<Nat, n> Keep(Nat n @ DOMAIN(0), Vec<Nat, n> values @ DOMAIN(1)) => values;
"""
    consumer = """module TripletClient;
import TripletProvider as Provider;
public definition (Nat, Vec<Nat, n>, Nat) Route(
    Nat n @ DOMAIN(0), Nat low @ DOMAIN(1), Vec<Nat, n> values @ DOMAIN(1), Nat high @ DOMAIN(1)
) => let (first, kept, last) = Provider.Build(n, low, values, high) in
    (first + 1, Provider.Keep(n, kept), last + 2);
public definition (Nat, Vec<Nat, n>, Nat) RouteMatch(
    Nat n @ DOMAIN(0), (Nat, Vec<Nat, n>, Nat) values @ DOMAIN(1)
) => match (values) {
    (first, kept, last) => (first + 1, Provider.Keep(n, kept), last + 2),
};
"""
    batch = rocq_cache.BatchChecker(prefix="holdfast-triplet-replay-")
    for domain in ("NatExact", "NatBound"):
        with tempfile.TemporaryDirectory(prefix="holdfast-graded-triplet-") as temporary:
            workspace = Path(temporary)
            lib = _write(workspace, "library", "v1", {}, "TripletProvider") / "module.hf"
            client = _write(workspace, "main", "v1", {"library": "v1"}, "TripletClient") / "module.hf"
            lock = workspace / "holdfast.lock.json"
            bundle = workspace / "checked.json"
            lock_command = ["lock-package", str(workspace), "main", "v1", "--output", str(lock)]
            build_command = ["build-package", str(workspace), str(lock), "--output", str(bundle)]
            lib.write_text(provider.replace("DOMAIN", domain), encoding="utf-8")
            source = consumer.replace("DOMAIN", domain)
            client.write_text(source, encoding="utf-8")
            _fmt(client)
            status, _, error = _parser_command(lock_command)
            ensure(status == 0, error)
            status, _, error = _parser_command(build_command)
            ensure(status == 0, error)

            checked = bundle.read_bytes()
            emitted = json.loads(checked)["modules"]["TripletClient"]
            ensure(all(f"Graded replay {name} {domain}: SHA256" in emitted for name in ("Route", "RouteMatch")),
                   "missing locked triplet certificate")
            [module] = re.findall(r"^Module (HoldFastPackage_\S+)\.", emitted, re.MULTILINE)
            [route] = re.findall(r"^Definition (\S+_Route) :", emitted, re.MULTILINE)
            [route_match] = re.findall(r"^Definition (\S+_RouteMatch) :", emitted, re.MULTILINE)
            rocq_cache.replay_gallina(
                "Triplet",
                emitted,
                f"""
Import {module}.
Theorem triplet_route_preserves_order : forall n low (values : @holdfast_Vec nat n) high,
  {route} n low values high = (low + 1, (values, high + 2)) /\\
  {route_match} n (low, (values, high)) = (low + 1, (values, high + 2)).
Proof. split; reflexivity. Qed.
Print Assumptions triplet_route_preserves_order.
""",
                expected_reports=1,
                audit_module="Triplet",
                batch=batch,
            )

            client.write_text(source.replace(f"high @ {domain}(1)", f"high @ {domain}(0)"), encoding="utf-8")
            _fmt(client)
            status, _, error = _parser_command(lock_command)
            ensure(status == 0, error)
            status, stdout, error = _parser_command(build_command)
            ensure(status == 1 and not stdout and "binder 'high'" in error and "computation demand" in error, error)
            ensure(bundle.read_bytes() == checked, "refused triplet allowance replaced the checked bundle")
    batch.verify_all(timeout=600)


def cases() -> list[Case]:
    return [Case("exact-natural zero type-use substitution law", _type_irrelevance, lane="toolchain"),
            Case("paired graded and ordinary audio routing replay", _audio_route, lane="toolchain"),
            Case("independent Q25by telemetry protocol client comparison",
                 _graded_protocol_client_comparison, lane="toolchain"),
            Case("locked graded triplet elimination preserves field order and demand",
                 _locked_wide_tuple, lane="toolchain"),
            Case("default graded replay in a locked package", _locked_grading, lane="toolchain"),
            Case("graded dependent calls through a locked import", _locked_graded_import, lane="toolchain"),
            Case("graded dependent calls through a transitive locked import", _locked_transitive_grade_import,
                 lane="toolchain"),
            Case("graded higher-order calls and callbacks through a locked import", _locked_graded_callback_import,
                 lane="toolchain"),
            Case("dependent partial calls infer callback types through a locked import",
                 _locked_dependent_partial_callback, lane="toolchain"),
            Case("locked callable substitution agrees with retained computation and dependency rows",
                 _locked_simultaneous_grade_substitution, lane="toolchain"),
            Case("indexed record motives type tuples of callbacks through a locked import",
                 _locked_indexed_record_callbacks, lane="toolchain"),
            Case("exported indexed records retain their identity and extent through locked builds",
                 _locked_exported_indexed_record, lane="toolchain"),
            Case("exported indexed records retain type arguments and extent through locked builds",
                 _locked_polymorphic_indexed_record, lane="toolchain"),
            Case("indexed record projections retain locked callable and type-use evidence",
                 _locked_indexed_record_projection, lane="toolchain"),
            Case("graded type-polymorphic calls through a locked import", _locked_graded_type_import,
                 lane="toolchain"),
            Case("graded box callable and locked module interfaces", _locked_graded_box_import,
                 lane="toolchain"),
            Case("locked box projections and eliminators retain graded callable interfaces",
                 _locked_box_result_projection, lane="toolchain"),
            Case("locked sum elimination infers an indexed callback interface",
                 _locked_sum_callback_elimination, lane="toolchain"),
            Case("locked box construction and elimination respect the provider domain",
                 _locked_box_declaration_domain, lane="toolchain")]
