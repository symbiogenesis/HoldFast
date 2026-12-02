# SPDX-License-Identifier: Apache-2.0
"""Exercise package-owned case selection, replay, and exact rejection."""

from __future__ import annotations

import shutil
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import cast

from tests.harness import TOOLS, Case, ensure, raises
from toolchain import package_cases, packages

ROOT = TOOLS.parent
MANIFEST = ROOT / "examples/copy_service.cases.toml"


def _selection() -> None:
    listed = package_cases.run_manifest(ROOT, MANIFEST, names=("overlapping-spans", "copy-service-observations"),
                                        list_only=True)
    ensure(listed["cases"] == [
        {"name": "copy-service-observations", "kind": "native"},
        {"name": "overlapping-spans", "kind": "reject"},
    ], f"selection did not preserve manifest order: {listed}")
    with raises(ValueError) as error:
        package_cases.run_manifest(ROOT, MANIFEST, names=("missing",), list_only=True)
    ensure("unknown package cases: missing" in str(error.exception), str(error.exception))


def _copy_service() -> None:
    report = package_cases.run_manifest(ROOT, MANIFEST)
    native, replay, refusal = cast("list[dict[str, object]]", report["cases"])
    ensure(native["endpoint"] == "native-c11-observation", f"unexpected native endpoint: {native}")
    ensure(replay["endpoint"] == "emitted-gallina" and replay["kernel_assumptions"] == [],
           f"unexpected replay evidence: {replay}")
    ensure(replay["source_sha256"] == native["source_sha256"], "cases used different copy-service source")
    diagnostic = cast("dict[str, object]", refusal["diagnostic"])
    ensure(refusal["endpoint"] == "source-diagnostic"
           and diagnostic["kind"] == "type" and "disjoint" in str(diagnostic["message"]),
           f"wrong rejection: {refusal}")

    with TemporaryDirectory(prefix="holdfast-package-case-") as temporary:
        directory = Path(temporary)
        fixture = "copy_service_cases/overlapping.hf"
        (directory / fixture).parent.mkdir()
        shutil.copyfile(MANIFEST.parent / fixture, directory / fixture)
        path = directory / MANIFEST.name
        negative = MANIFEST.read_text(encoding="utf-8").split("[[case]]")[-1]
        path.write_text("schema = 1\n[[case]]\n" + negative.replace("column = 26", "column = 27"),
                        encoding="utf-8")
        with raises(ValueError) as error:
            package_cases.run_manifest(ROOT, path)
        ensure("observed Diagnostic(kind='type', line=15, column=26)" in str(error.exception), str(error.exception))
        path.write_text("schema = 1\n[[case]]\n" + negative.replace('"disjoint"', '"uninitialized"'), encoding="utf-8")
        with raises(ValueError) as error:
            package_cases.run_manifest(ROOT, path)
        ensure("containing 'uninitialized'" in str(error.exception), str(error.exception))


def _locked_proofs() -> None:
    with TemporaryDirectory(prefix="holdfast-locked-package-case-") as temporary:
        directory = Path(temporary)
        workspace = directory / "workspace"
        shutil.copytree(ROOT / "examples/packages", workspace)
        lock = directory / "scale.lock"
        locked = packages.lock_package(ROOT, workspace, "scale", "v1", lock)
        manifest = directory / "holdfast-cases.toml"
        manifest.write_text("""schema = 1
[[case]]
name = "scale-proof"
kind = "replay"
workspace = "workspace"
lock = "scale.lock"
""", encoding="utf-8")
        result = package_cases.run_manifest(ROOT, manifest)
        (case,) = cast("list[dict[str, object]]", result["cases"])
        ensure(case["lock_sha256"] == locked["lock_sha256"], f"replay did not bind the lock: {case}")
        ensure(case["kernel_assumptions"] == [], f"unexpected assumptions: {case}")
        hashes = cast("dict[str, str]", case["gallina_sha256"])
        ensure(len(hashes) == 3, f"missing prelude, provider, or caller proof: {hashes}")


def cases() -> list[Case]:
    return [
        Case("package case selection from an authored manifest", _selection),
        Case("copy-service manifest runs, cold-replays, and matches the exact rejection", _copy_service,
             lane="toolchain"),
        Case("package replay case verifies the entire locked proof closure", _locked_proofs, lane="toolchain"),
    ]
