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
           and diagnostic["kind"] == "type" and diagnostic["rule"] == "loan.span-argument-disjointness",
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
        ensure("'column': 26" in str(error.exception), str(error.exception))
        path.write_text("schema = 1\n[[case]]\n" + negative.replace(
            "loan.span-argument-disjointness", "refinement.nonzero-divisor"), encoding="utf-8")
        with raises(ValueError) as error:
            package_cases.run_manifest(ROOT, path)
        ensure("refinement.nonzero-divisor" in str(error.exception)
               and "loan.span-argument-disjointness" in str(error.exception), str(error.exception))
        legacy = negative.replace('rule = "loan.span-argument-disjointness"', 'message_contains = "disjoint"')
        path.write_text("schema = 1\n[[case]]\n" + legacy, encoding="utf-8")
        result = package_cases.run_manifest(ROOT, path)
        (legacy_case,) = cast("list[dict[str, object]]", result["cases"])
        ensure("rule" not in cast("dict[str, object]", legacy_case["diagnostic"]), str(legacy_case))
        path.write_text("schema = 1\n[[case]]\n" + legacy.replace('"disjoint"', '"uninitialized"'), encoding="utf-8")
        with raises(ValueError) as error:
            package_cases.run_manifest(ROOT, path)
        ensure("containing 'uninitialized'" in str(error.exception), str(error.exception))


def _rule_manifest() -> None:
    with TemporaryDirectory(prefix="holdfast-rule-case-") as temporary:
        directory = Path(temporary)
        path = directory / "cases.toml"
        path.write_text("""schema = 1
[[case]]
name = "unknown-rule"
kind = "reject"
source = "input.hf"
diagnostic = { kind = "type", line = 2, column = 1, rule = "refinement.unknown" }
""", encoding="utf-8")
        (directory / "input.hf").write_text("module M;\n", encoding="utf-8")
        with raises(ValueError) as error:
            package_cases.run_manifest(ROOT, path, list_only=True)
        ensure("unknown diagnostic rule 'refinement.unknown'" in str(error.exception), str(error.exception))


def _typed_rules() -> None:
    sources = {
        "nonzero-divisor": ("public definition Nat Divide(Nat a, Nat b) => a / b;", " / ",
                            "refinement.nonzero-divisor"),
        "subtraction-bound": ("public definition Nat Subtract(Nat a, Nat b) => a - b;", " - ",
                              "refinement.nat-subtraction-bound"),
    }
    with TemporaryDirectory(prefix="holdfast-typed-cases-") as temporary:
        directory = Path(temporary)
        manifest = directory / "cases.toml"
        entries = ["schema = 1\n"]
        for name, (body, operator, rule) in sources.items():
            (directory / f"{name}.hf").write_text(f"module M;\n{body}\n", encoding="utf-8")
            entries.append(f"""[[case]]
name = "{name}"
kind = "reject"
source = "{name}.hf"
diagnostic = {{ kind = "type", line = 2, column = {body.index(operator) + 2}, rule = "{rule}" }}
""")
        manifest.write_text("\n".join(entries), encoding="utf-8")
        result = package_cases.run_manifest(ROOT, manifest)
        observed = [cast("dict[str, object]", case["diagnostic"])["rule"]
                    for case in cast("list[dict[str, object]]", result["cases"])]
        ensure(observed == [item[2] for item in sources.values()], str(result))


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


def _locked_rule() -> None:
    with TemporaryDirectory(prefix="holdfast-locked-rule-") as temporary:
        directory = Path(temporary)
        workspace = directory / "workspace"
        shutil.copytree(ROOT / "examples/packages", workspace)
        source = workspace / "scale/v1/Calibration.hf"
        call = "public definition Nat Call(Nat n) => Guarded(n);"
        source.write_text("""module Scale.Calibration;
public definition Nat Guarded(Nat n)
    requires n > 0
    => n;
""" + call + "\n", encoding="utf-8")
        lock = directory / "scale.lock"
        packages.lock_package(ROOT, workspace, "scale", "v1", lock)
        manifest = directory / "cases.toml"
        text = f"""schema = 1
[[case]]
name = "unproved-call-condition"
kind = "reject"
workspace = "workspace"
lock = "scale.lock"
diagnostic = {{ kind = "type", line = 5, column = {call.index("Guarded") + 1}, rule = "contract.boolean-precondition", module = "Scale.Calibration" }}
"""
        manifest.write_text(text, encoding="utf-8")
        result = package_cases.run_manifest(ROOT, manifest)
        (case,) = cast("list[dict[str, object]]", result["cases"])
        diagnostic = cast("dict[str, object]", case["diagnostic"])
        ensure(diagnostic["module"] == "Scale.Calibration" and diagnostic["rule"] == "contract.boolean-precondition",
               str(case))
        manifest.write_text(text.replace("Scale.Calibration", "Weights.Measure"), encoding="utf-8")
        with raises(ValueError) as error:
            package_cases.run_manifest(ROOT, manifest)
        ensure("Weights.Measure" in str(error.exception) and "Scale.Calibration" in str(error.exception),
               str(error.exception))


def cases() -> list[Case]:
    return [
        Case("package case selection from an authored manifest", _selection),
        Case("unknown package diagnostic rule refused during manifest validation", _rule_manifest),
        Case("copy-service manifest runs, cold-replays, and matches the exact rejection", _copy_service,
             lane="toolchain"),
        Case("mathematical arithmetic rejection cases bind the checker rule", _typed_rules, lane="toolchain"),
        Case("package replay case verifies the entire locked proof closure", _locked_proofs, lane="toolchain"),
        Case("locked package rejection case binds the module and checker rule", _locked_rule, lane="toolchain"),
    ]
