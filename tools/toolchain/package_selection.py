# SPDX-License-Identifier: Apache-2.0
"""Explain and execute development selections for [package cases](package_cases.py)."""

from __future__ import annotations

import json
import os
import platform
import shutil
import subprocess
import sys
import time
from collections import defaultdict, deque
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import TypedDict, cast

from toolchain import (
    assurance_presets,
    env,
    package_cases,
    packages,
    parser,
    proofenv,
    rocq_cache,
)
from toolchain.ast import MAX_SOURCE_BYTES, HoldFastError
from toolchain.atomic import atomic_path
from toolchain.documentation import DocumentationSource
from toolchain.hashing import file_sha256, sha256_bytes, toolchain_source_hashes
from toolchain.jsonutil import canonical_bytes, exceeds_nesting, json_digest, unique_object
from toolchain.package_cases import Case, CheckedCase
from toolchain.package_navigation import Site
from toolchain.source_file import SourceFile, check_destination, ensure_unchanged
from toolchain.surface_syntax import strip_spans

type Object = dict[str, object]
MAX_BASELINE = 16 * 1024 * 1024


class Declaration(TypedDict):
    kind: str
    site: int
    syntax: str
    reads: list[str]
    documentation: Object | None


class Component(TypedDict):
    inputs: dict[str, str]
    declarations: dict[str, Declaration]
    runtime: str | None
    erased_c: str | None


class Snapshot(TypedDict):
    manifest: str
    manifest_sha256: str
    profile: dict[str, str]
    components: dict[str, Component]
    cases: dict[str, dict[str, str]]


def _profile(root: Path, compiled: parser.Build, cases: tuple[Case, ...]) -> dict[str, str]:
    packages._recheck_parser(root, compiled)
    profile = {
        "frontend": json_digest(packages._producer(root, compiled)),
        "generators": json_digest(toolchain_source_hashes(root, root / "tools/toolchain")),
        "target": json_digest([platform.system(), platform.release(), platform.machine()]),
        "process": json_digest([repr(sys.flags), sys.path, str(Path.cwd())]),
        # WSL issues a new Windows interop socket for each native process.
        "environment": json_digest({k: v for k, v in os.environ.items() if k != "WSL_INTEROP"}),
    }
    if any(case.kind == "native" for case in cases):
        cc = shutil.which("cc")
        ccomp = env.resolve_ccomp()
        profile["native"] = json_digest([cc, file_sha256(Path(cc)) if cc is not None else None,
                                         str(ccomp), file_sha256(ccomp) if ccomp is not None else None])
    if any(case.kind == "replay" for case in cases):
        compiler = proofenv.rocq_command()
        checker = proofenv.rocqchk_command()
        profile["cold-replay"] = json_digest([
            compiler, rocq_cache.compiler_sha256(compiler), checker, rocq_cache.compiler_sha256(checker),
            rocq_cache._rocqchk_lib_fingerprint(str(Path(checker[0]).resolve())),
        ])
    return profile


@dataclass
class _Watch:
    root: Path
    compiled: parser.Build
    manifest: SourceFile
    cases: tuple[Case, ...]
    profile: dict[str, str]
    files: dict[Path, SourceFile] = field(default_factory=dict)
    locks: dict[tuple[Path, Path], set[Path]] = field(default_factory=dict)
    settings: dict[str, str] = field(default_factory=dict)

    def read(self, path: Path, limit: int = MAX_SOURCE_BYTES) -> SourceFile:
        if path not in self.files:
            self.files[path] = package_cases._read_input(path, limit)
        return self.files[path]

    def locked(self, workspace: Path, path: Path) -> bytes:
        lock = self.read(path, packages.MAX_INPUT_BYTES).data
        key = (workspace, path)
        if key not in self.locks:
            self.locks[key] = packages.recheck_locked_inputs(self.root, *key, lock, compiled=self.compiled)
        return lock

    def inputs(self, case: Case) -> tuple[str, bytes, dict[str, str]]:
        def relative(path: Path) -> str:
            return path.relative_to(self.manifest.path.parent).as_posix()

        if case.source is not None:
            data = self.read(case.source).data
            return relative(case.source), data, {relative(case.source): sha256_bytes(data)}
        if case.lock is None or case.workspace is None:
            raise ValueError("missing locked inputs")
        lock = self.locked(case.workspace, case.lock)
        key = (case.workspace, case.lock)
        files = {relative(path): file_sha256(path) for path in self.locks[key]}
        files[relative(case.lock)] = sha256_bytes(lock)
        return f"locked:{relative(case.workspace)}:{relative(case.lock)}", lock, files

    def recheck(self) -> None:
        ensure_unchanged(self.manifest)
        for source in self.files.values():
            ensure_unchanged(source)
        for workspace, lock in self.locks:
            packages.recheck_locked_inputs(self.root, workspace, lock, self.files[lock].data, compiled=self.compiled)
        if self.profile != _profile(self.root, self.compiled, self.cases):
            raise ValueError("package selection environment or tools changed")


def _syntax_digest(syntax: object) -> str:
    return json_digest(strip_spans(cast("parser.Json", syntax)))


def _component(build: CheckedCase, inputs: dict[str, str], *, native: bool) -> Component:
    declarations = {}
    documents = {}
    for module, checked in build.outputs.items():
        body = build.sources[module]
        documents[module] = DocumentationSource(body)
        ast = json.loads(checked.syntax)["ast"]
        _, owners = assurance_presets._collect_module_declarations("", module, body, ast)
        declarations.update(owners)
    # Use the same resolved references and instance edges as package assurance.
    # Include all modules for conservative attribution of unresolved uses.
    dependencies = assurance_presets._declaration_dependencies(
        declarations, build.navigation, {module: set(build.outputs) for module in build.outputs},
    )

    def name(site: Site) -> str:
        return f"{site.module}.{declarations[site].declaration}"

    graph: dict[str, Declaration] = {}
    for site, owner in declarations.items():
        start = Site.at(site.module, owner.syntax).start
        doc = documents[site.module].at_offset(start)
        if name(site) in graph:
            raise ValueError("ambiguous declaration identity, use whole component")
        graph[name(site)] = {
            "kind": str(owner.syntax["kind"]), "site": start,
            "syntax": _syntax_digest(owner.syntax),
            "reads": sorted(name(dep) for dep in dependencies[site] if dep != site),
            "documentation": doc.record() if doc else None,
        }
    runtime = erased_c = None
    if native:
        # Only top-level proof bodies may differ. Compare the full remaining
        # syntax, including public laws, and independently compare the C bytes.
        output, = build.outputs.values()
        tree = json.loads(output.syntax)["ast"]
        for item in tree["declarations"]:
            if item["kind"] in ("theorem", "lemma"):
                item.pop("body", None)
        runtime = _syntax_digest(tree)
        erased_c = sha256_bytes(build.lower().c_source.encode("utf-8"))
    return {"inputs": inputs, "declarations": graph, "runtime": runtime, "erased_c": erased_c}


def _changed(old: dict[str, str], new: dict[str, str]) -> list[str]:
    return sorted(key for key in old.keys() | new.keys() if old.get(key) != new.get(key))


def _declaration_plan(
    old: dict[str, Declaration], new: dict[str, Declaration], rerun: bool, reason: str,
) -> list[Object]:
    # Traverse the union, since in the current graph a deleted producer can
    # no longer lead to the declaration that used to read it.
    readers: dict[str, set[str]] = defaultdict(set)
    paths: dict[str, list[str]] = {}
    removed = {}
    added = {}
    for key in sorted(old.keys() | new.keys()):
        before, after = old.get(key), new.get(key)
        previous = set(before["reads"]) if before else set()
        current = set(after["reads"]) if after else set()
        for producer in previous | current:
            readers[producer].add(key)
        if previous - current:
            removed[key] = sorted(previous - current)
        if before and current - previous:
            added[key] = sorted(current - previous)
        if not before or not after or before["syntax"] != after["syntax"] or current != previous:
            paths[key] = [key]
    queue = deque(paths)
    while queue:
        changed = queue.popleft()
        for reader in sorted(readers[changed]):
            if reader not in paths:
                paths[reader] = [reader, *paths[changed]]
                queue.append(reader)
    results: list[Object] = []
    for key in sorted(old.keys() | new.keys()):
        decl = new[key] if key in new else old[key]
        results.append({
            "name": key, "endpoint": "proof" if decl["kind"] in ("lemma", "theorem") else "elaboration",
            "rerun": rerun and key in new, "removed": key not in new, "byte": decl["site"],
            "reason": ("removed declaration" if key not in new else "declaration or read changed" if key in paths
                       else reason), "path": paths.get(key, []), "removed_reads": removed.get(key, []),
            "added_reads": added.get(key, []), "documentation": decl["documentation"] if key in new else None,
        })
    return results


def _baseline(source: SourceFile) -> Snapshot:
    if exceeds_nesting(source.data, 32):
        raise ValueError("excessive baseline nesting")
    data = json.loads(source.data, object_pairs_hook=unique_object)
    if (not isinstance(data, dict) or data.get("schema") != "package-selection-v1"
            or not isinstance(snapshot := data.get("snapshot"), dict)
            or not isinstance(results := data.get("passed"), dict)
            or not isinstance(snapshot.get("cases"), dict) or snapshot["cases"].keys() != results.keys()
            or not results or data.get("sha256") != json_digest([snapshot, results])):
        raise ValueError("expected an intact baseline from a complete passing manifest")
    return cast("Snapshot", snapshot)


def _save(path: Path, watch: _Watch, snapshot: Snapshot, reports: list[Object]) -> None:
    for source in [watch.manifest.path, *watch.files, *(p for paths in watch.locks.values() for p in paths)]:
        check_destination(source, path)
    passed = {str(report["name"]): json_digest(report) for report in reports}
    if passed.keys() != snapshot["cases"].keys():
        raise ValueError("partial runs cannot replace a baseline")
    raw = canonical_bytes({"schema": "package-selection-v1", "snapshot": snapshot, "passed": passed,
                           "sha256": json_digest([snapshot, passed])}) + b"\n"
    if len(raw) > MAX_BASELINE:
        raise ValueError("package selection baseline exceeds size budget")
    with atomic_path(path) as pending:
        pending.write_bytes(raw)
        watch.recheck()


def _case_inputs(watch: _Watch, case: Case, component: str) -> dict[str, str]:
    result = {"component": component, "kind": case.kind}
    if case.production_lock is not None and case.workspace is not None:
        lock = watch.locked(case.workspace, case.production_lock)
        result["production_lock"] = case.production_lock.relative_to(watch.manifest.path.parent).as_posix()
        result["production_lock_sha256"] = sha256_bytes(lock)
    if case.kind == "native":
        if case.harness is not None:
            result["harness"] = case.harness.relative_to(watch.manifest.path.parent).as_posix()
            result["harness_sha256"] = sha256_bytes(watch.read(case.harness).data)
        if case.providers:
            result["providers"] = json_digest([
                (path.relative_to(watch.manifest.path.parent).as_posix(), sha256_bytes(watch.read(path).data))
                for path in case.providers
            ])
        if case.expected_stdout is not None:
            result["expected_stdout"] = sha256_bytes(case.expected_stdout.encode("utf-8"))
        result["timeout_seconds"] = str(case.timeout_seconds)
        if case.required_observations:
            result["required_observations"] = json_digest(case.required_observations)
        if case.expected_trace:
            result["expected_trace"] = json_digest(case.expected_trace)
        result["endpoint"] = "native-c11-observation"
    elif case.diagnostic is not None:
        result["diagnostic"] = json_digest(asdict(case.diagnostic))
        result["endpoint"] = "source-diagnostic"
    else:
        if case.required_claims:
            result["required_claims"] = json_digest([case.required_claims, case.claim_sha256])
        result["endpoint"] = "source-verified" if case.lock is not None else "emitted-gallina"
    if case.name in watch.settings:
        result["settings"] = watch.settings[case.name]
    return result


def _uses_preprocessor(watch: _Watch, case: Case) -> bool:
    return case.harness is not None and any(
        mark in watch.read(path).data for path in (case.harness, *case.providers) for mark in (b"#", b"%:", b"??=")
    )


def _select(watch: _Watch, old: Snapshot | None) -> tuple[Snapshot, dict[str, CheckedCase], list[Object], Object]:
    path = str(watch.manifest.path)
    snapshot: Snapshot = {
        "manifest": path, "manifest_sha256": sha256_bytes(watch.manifest.data), "profile": watch.profile,
        "cases": {}, "components": {},
    }
    force = ""
    if old is None:
        force = "no complete baseline"
    elif old["manifest"] != path:
        force = "different manifest"
    elif changes := _changed(old["profile"], watch.profile):
        force = f"build profile changed: {', '.join(changes)}"
    planned: list[Object] = []
    builds: dict[str, CheckedCase] = {}
    checks: Object = {}
    groups: dict[str, list[Case]] = defaultdict(list)
    closures = {}
    for case in watch.cases:
        key, data, inputs = watch.inputs(case)
        groups[key].append(case)
        closures[key] = data, inputs
        snapshot["cases"][case.name] = _case_inputs(watch, case, key)

    for key, group in groups.items():
        data, inputs = closures[key]
        previous = old["components"].get(key) if old else None
        changed = _changed(previous["inputs"] if previous else {}, inputs)
        native = any(case.kind == "native" for case in group)
        positive = next((case for case in group if case.kind != "reject"), None)
        refresh = bool(force or changed or previous is None or (native and previous["erased_c"] is None)
                       or (positive is not None and not previous["declarations"]))
        if not refresh:
            component = previous
            reason = "unchanged component and profile"
        else:
            component: Component = {"inputs": inputs, "declarations": {}, "runtime": None, "erased_c": None}
            reason = force or "whole component recheck"
            if positive is not None:
                try:
                    build = CheckedCase.check(watch.root, watch.compiled, positive, data, trace=True)
                    component = _component(build, inputs, native=native)
                    builds[key] = build
                except (HoldFastError, ValueError):
                    # The ordinary run must still reach its own located diagnostic.
                    reason = "incomplete graph, recheck whole component"
        snapshot["components"][key] = component
        unavailable = refresh and positive is not None and key not in builds
        checks[key] = {
            "changed_inputs": changed, "reason": reason,
            "declarations": [] if unavailable else _declaration_plan(
                previous["declarations"] if previous else {}, component["declarations"], refresh, reason,
            ),
        }

    for case in watch.cases:
        current = snapshot["cases"][case.name]
        key = current["component"]
        component = snapshot["components"][key]
        before = old["components"].get(key) if old else None
        previous_case = old["cases"].get(case.name) if old else None
        changed = _changed(before["inputs"] if before else {}, component["inputs"])
        fields = _changed(previous_case or {}, current)
        rerun = True
        if force:
            why = force
        elif fields:
            why = f"changed case inputs: {', '.join(fields)}"
        elif case.kind != "reject" and not component["declarations"]:
            why = "no usable declaration graph, recheck whole component"
        elif _uses_preprocessor(watch, case):
            why = "untracked preprocessor inputs, rerun native case"
        elif not changed:
            why = "unchanged case inputs, source closure and build profile"
            rerun = False
        elif (case.kind == "native" and before is not None and component["erased_c"] is not None
              and before["erased_c"] == component["erased_c"] and before["runtime"] == component["runtime"]):
            why = "unchanged non-proof syntax, emitted C, harness and build profile"
            rerun = False
        else:
            why = f"changed component inputs: {', '.join(changed)}"
        planned.append({
            **case.summary(), "endpoint": current["endpoint"], "rerun": rerun,
            "reason": why, "inputs": current, "changes": changed, "component_sha256": json_digest(component["inputs"]),
        })
    return snapshot, builds, planned, checks


def run(
    root: Path, manifest: Path, *, affected: Path | None = None,
    save_baseline: Path | None = None, list_only: bool = False,
) -> Object:
    """Select against a local full run. Never publish passing evidence for skipped work."""
    if (save_baseline is None) == (affected is None) or (save_baseline is not None and list_only):
        raise ValueError("choose an affected run or save a complete, executed baseline")
    start = time.perf_counter_ns()
    source = package_cases._read_input(manifest.absolute().parent.resolve(strict=True) / manifest.name, 64 * 1024)
    cases = package_cases._load_cases(source)
    previous = None
    baseline = None
    if affected is not None and affected.exists():
        baseline = package_cases._read_input(affected, MAX_BASELINE)
        previous = _baseline(baseline)
    if save_baseline is not None and save_baseline.exists():
        existing = package_cases._read_input(save_baseline, MAX_BASELINE)
        if _baseline(existing)["manifest"] != str(source.path):
            raise ValueError("save path contains a baseline for a different manifest")
    reports: list[Object] = []
    with parser.cached_build(root) as compiled:
        watch = _Watch(root, compiled, source, cases, _profile(root, compiled, cases))
        if baseline is not None:
            watch.files[baseline.path] = baseline
        snapshot, builds, planned, checks = _select(watch, previous)
        watch.recheck()
        ready = time.perf_counter_ns()
        selected = [case for case, plan in zip(cases, planned, strict=True) if plan["rerun"]]
        if not list_only:
            for case in selected:
                key = snapshot["cases"][case.name]["component"]
                try:
                    result = package_cases._run_case(root, compiled, case, prepared=builds.get(key))
                except (OSError, RuntimeError, ValueError, subprocess.TimeoutExpired) as error:
                    raise ValueError(f"package case {case.name!r}: {error}") from error
                reports.append({**case.summary(), **result})
            if save_baseline is not None:
                _save(save_baseline, watch, snapshot, reports)
            else:
                watch.recheck()
    return {
        "schema": 1, "manifest_sha256": snapshot["manifest_sha256"], "listed": list_only,
        "baseline_sha256": sha256_bytes(baseline.data) if baseline else None,
        "snapshot_sha256": json_digest(snapshot), "profile": watch.profile,
        "selection": planned, "components": checks, "cases": reports,
        "removed_cases": sorted(previous["cases"].keys() - snapshot["cases"].keys()) if previous else [],
        "selection_ns": ready - start, "elapsed_ns": time.perf_counter_ns() - start,
    }
