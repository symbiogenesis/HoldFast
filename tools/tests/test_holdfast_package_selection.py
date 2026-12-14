# SPDX-License-Identifier: Apache-2.0
"""Compare the affected package runner with independent, cold, full manifest runs."""

from __future__ import annotations

import os
import shutil
import time
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast
from unittest.mock import patch

from tests.fixtures import package_change_probes as trial
from tests.harness import TOOLS, Case, ensure, raises
from toolchain import package_cases, package_selection, packages, timings

ROOT = TOOLS.parent
type Object = dict[str, object]


def _prepare(directory: Path) -> Path:
    examples = ROOT / "examples"
    shutil.copyfile(examples / trial.SOURCE, directory / trial.SOURCE)
    shutil.copytree(examples / "copy_service_cases", directory / "copy_service_cases")
    workspace = directory / "workspace"
    shutil.copytree(examples / "packages", workspace)
    packages.lock_package(ROOT, workspace, "scale", "v1", directory / "scale.lock")
    manifest = directory / trial.MANIFEST
    manifest.write_text((examples / trial.MANIFEST).read_text(encoding="utf-8") + trial.EXTRA_CASE, encoding="utf-8")
    return manifest


def _selected(report: Object) -> tuple[str, ...]:
    plans = cast("list[Object]", report["selection"])
    ensure(all(p["reason"] and p["endpoint"] for p in plans), "unexplained selection")
    return tuple(str(p["name"]) for p in plans if p["rerun"])


def _observations(report: Object) -> dict[str, Object]:
    rows = cast("list[Object]", report["cases"])
    return {str(item["name"]): item for item in rows}


def _compare(manifest: Path, baseline: Path, prior: dict[str, Object], probe: trial.Probe) -> Object:
    preview = package_selection.run(ROOT, manifest, affected=baseline, list_only=True)
    actual = _selected(preview)
    ensure(actual == probe.selected and preview["cases"] == [],
           f"{probe.name} expected {probe.selected}, got {actual}: {preview['selection']}")
    checks = cast("dict[str, Object]", preview["components"])
    declarations = cast("list[Object]", checks[trial.SOURCE]["declarations"])
    if probe.name == "private body":
        owner = next(row for row in declarations if row["name"] == "Examples.CopyService.Take")
        ensure("Examples.CopyService.ReadU32" in cast("list[str]", owner["path"]), str(owner))
    if probe.name == "provider":
        graph = cast("list[Object]", checks["locked:workspace:scale.lock"]["declarations"])
        owner = next(row for row in graph if row["name"] == "Scale.Calibration.ScaleReadings")
        ensure(owner["path"] == ["Scale.Calibration.ScaleReadings", "Scale.Calibration.ReadScale",
                                  "Weights.Measure.Weight:IMeasured.Measure"], str(owner))
    if probe.name == "removed dependency":
        owner = next(row for row in declarations if row["name"] == "Examples.CopyService.ViewValid")
        ensure("Examples.CopyService.CAPACITY" in cast("list[str]", owner["removed_reads"]), str(owner))
    if probe.name == "documentation":
        owner = next(row for row in declarations if row["name"] == "Examples.CopyService.SlotIndex")
        ensure("wire index" in str(owner["documentation"]), str(owner))
    measurements: Object = {
        "edit": probe.name, "selected": actual, "surplus_cases": sorted(set(actual) - set(probe.selected)),
        "preview_ns": preview["elapsed_ns"], "expected_failure": probe.failure,
    }
    if probe.failure:
        start = time.perf_counter_ns()
        with raises(ValueError) as selective:
            package_selection.run(ROOT, manifest, affected=baseline)
        middle = time.perf_counter_ns()
        with raises(ValueError) as full:
            package_cases.run_manifest(ROOT, manifest)
        end = time.perf_counter_ns()
        ensure(probe.failure in str(selective.exception) and str(selective.exception) == str(full.exception),
               f"{probe.name} mismatch: {selective.exception} vs {full.exception}")
        return {**measurements, "selected_ns": middle - start, "fresh_ns": end - middle}
    result = package_selection.run(ROOT, manifest, affected=baseline)
    answers = _observations(result)
    start = time.perf_counter_ns()
    fresh = _observations(package_cases.run_manifest(ROOT, manifest))
    end = time.perf_counter_ns()
    ensure(tuple(answers) == probe.selected and tuple(fresh) == trial.ALL,
           f"{probe.name} run order: {tuple(answers)}, {tuple(fresh)}")
    for name, value in fresh.items():
        if name == trial.NATIVE and name not in answers:
            ensure(value["observations"] == prior[name]["observations"], f"stale native skip on {probe.name}")
            before = cast("Object", prior[name]["lowering_receipt"])
            now = cast("Object", value["lowering_receipt"])
            ensure(before["lowered_c_sha256"] == now["lowered_c_sha256"], f"changed C on {probe.name}")
        else:
            ensure(answers.get(name, prior[name]) == value, f"{probe.name} disagreed on {name}")
    return {**measurements, "selected_ns": result["elapsed_ns"], "fresh_ns": end - start}


def _probes() -> None:
    with TemporaryDirectory(prefix="holdfast-selection-") as temp:
        directory = Path(temp)
        manifest = _prepare(directory)
        baseline = directory / "baseline.json"
        saved = package_selection.run(ROOT, manifest, save_baseline=baseline)
        original = baseline.read_bytes()
        ensure(tuple(_observations(saved)) == trial.ALL, "baseline did not run all cases")
        unchanged = package_selection.run(ROOT, manifest, affected=baseline)
        ensure(_selected(unchanged) == () and unchanged["cases"] == [], "unchanged run earned a verdict")
        lock = directory / "scale.lock"
        locked = lock.read_bytes()
        comparisons = []
        for probe in trial.PROBES:
            path = directory / probe.file
            before = path.read_text(encoding="utf-8")
            ensure(probe.before in before, f"{probe.name} no longer applies")
            path.write_text(before.replace(probe.before, probe.after), encoding="utf-8")
            if probe.file == trial.PROVIDER:
                with raises(ValueError) as stale:
                    package_selection.run(ROOT, manifest, affected=baseline, list_only=True)
                ensure("stale package lock" in str(stale.exception), str(stale.exception))
                packages.lock_package(ROOT, directory / "workspace", "scale", "v1", lock)
            comparisons.append(_compare(manifest, baseline, _observations(saved), probe))
            ensure(baseline.read_bytes() == original, f"{probe.name} replaced the passing baseline")
            path.write_text(before, encoding="utf-8")
            if probe.file == trial.PROVIDER:
                lock.write_bytes(locked)
        if os.environ.get("HOLDFAST_SELECTION_TIMINGS") == "1":
            timings.write(ROOT / "out/package-selection.json", comparisons)


def _guards() -> None:
    with TemporaryDirectory(prefix="holdfast-selection-guards-") as temp:
        directory = Path(temp)
        manifest = _prepare(directory)
        baseline = directory / "baseline.json"
        no_baseline = package_selection.run(ROOT, manifest, affected=baseline, list_only=True)
        ensure(_selected(no_baseline) == trial.ALL and not baseline.exists(), "missing baseline must select all")
        with raises(ValueError):
            package_selection.run(ROOT, manifest, save_baseline=baseline, list_only=True)
        harness = directory / trial.HARNESS
        harness.write_text("#define EXAMPLE 1\n" + harness.read_text(encoding="utf-8"), encoding="utf-8")
        package_selection.run(ROOT, manifest, save_baseline=baseline)
        unknown = package_selection.run(ROOT, manifest, affected=baseline, list_only=True)
        ensure(_selected(unknown) == (trial.NATIVE,), "unknown harness dependencies must not be skipped")
        with patch.object(package_selection, "_component", side_effect=ValueError("unavailable declaration graph")):
            before = (directory / trial.SOURCE).read_bytes()
            (directory / trial.SOURCE).write_bytes(before + b"\n")
            fallback = package_selection.run(ROOT, manifest, affected=baseline, list_only=True)
            ensure(_selected(fallback) == (trial.NATIVE, trial.PROOF), "unknown graph lost component coverage")
            (directory / trial.SOURCE).write_bytes(before)
        with raises(ValueError):
            package_selection.run(ROOT, manifest, save_baseline=manifest)
        with patch.dict(os.environ, {"C_INCLUDE_PATH": str(directory)}):
            changed = package_selection.run(ROOT, manifest, affected=baseline, list_only=True)
            ensure(_selected(changed) == trial.ALL, "changed build environment was ignored")
        harness.write_text('#include "unknown.h"\n' + harness.read_text(encoding="utf-8"), encoding="utf-8")
        saved = baseline.read_bytes()
        with raises(ValueError) as missing:
            package_selection.run(ROOT, manifest, save_baseline=baseline)
        ensure("unknown.h" in str(missing.exception) and baseline.read_bytes() == saved, "failure lost baseline")

        def mutate(*_args: object, **_kwargs: object) -> Object:
            (directory / trial.SOURCE).write_bytes(b"late edit")
            return {}

        with patch.object(package_cases, "_run_case", side_effect=mutate), raises(OSError) as late:
            package_selection.run(ROOT, manifest, affected=baseline)
        ensure("source changed" in str(late.exception), str(late.exception))
        original = baseline.read_bytes().replace(b'"passed"', b'"partial"')
        baseline.write_bytes(original)
        with raises(ValueError):
            package_selection.run(ROOT, manifest, affected=baseline)
        ensure(baseline.read_bytes() == original, "invalid baseline replaced")


def cases() -> list[Case]:
    return [
        Case("affected package decisions agree with fresh cold success and failure controls", _probes, lane="toolchain"),
        Case("affected package baseline and stale-input controls", _guards, lane="toolchain"),
    ]
