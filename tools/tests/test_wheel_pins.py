# SPDX-License-Identifier: Apache-2.0
"""The bootstrap and generated tests accept only reviewed wheel bytes."""

import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
import zipfile
from datetime import UTC, datetime
from pathlib import Path
from unittest.mock import patch

from tests.harness import Case, ensure, raises
from toolchain import corpus, dependency_python, generated_tests, pyversion, wheel_pins

INDEPENDENT_CASES = True


def _bootstrap_requirements() -> None:
    root = corpus.find_root()
    version = dependency_python._uv_pin((root / dependency_python.PROJECT).read_text(encoding="utf-8"))
    files = wheel_pins.read(root)["uv"]

    def inspect(command: list[str], *, check: bool) -> None:
        ensure(check and command[:4] == [sys.executable, "-m", "pip", "install"]
               and {"--force-reinstall", "--only-binary=:all:", "--require-hashes", "--no-deps"} <= set(command),
               "bootstrap may reuse an unverified wheel or build from source")
        pins = Path(command[command.index("-r") + 1]).read_text(encoding="ascii").split()
        ensure(pins[0] == f"uv=={version}" and set(pins[1:]) == {f"--hash=sha256:{value}" for value in files.values()},
               "pip received an incomplete digest set or an unexpected release")

    with patch.object(wheel_pins.subprocess, "run", side_effect=inspect) as run:
        wheel_pins.install_uv(root)
        run.assert_called_once()


def _wheel_inventory() -> None:
    root = corpus.find_root()
    version = dependency_python._uv_pin((root / dependency_python.PROJECT).read_text(encoding="utf-8"))
    versions = {"uv": version, **generated_tests.CANDIDATE_VERSIONS}
    pins = wheel_pins.read(root)
    releases = {dependency_python._pypi(name, versions[name]): {"urls": [
        {"filename": filename, "digests": {"sha256": digest}, "packagetype": "bdist_wheel"}
        for filename, digest in files.items()]} for name, files in pins.items()}
    with patch.object(dependency_python, "get_json", side_effect=releases.__getitem__):
        finding = dependency_python._verify_wheels(root, versions)
        ensure(finding.status == "current" and int(finding.current) == sum(map(len, pins.values())),
               "audit did not corroborate every wheel")
        records = releases[dependency_python._pypi("uv", version)]["urls"]
        records[0]["digests"] = {"sha256": "0" * 64}
        with raises(ValueError, msg="audit accepted a changed wheel digest"):
            dependency_python._verify_wheels(root, versions)
    with raises(ValueError, msg="stale hashes survived a generator upgrade"):
        dependency_python._updated_wheels(root, {"hypothesis": "0.0"}, pins)
    replacement = {"sortedcontainers-1.0-py3-none-any.whl": "a" * 64}
    updated = dependency_python._updated_wheels(root, {"sortedcontainers": "1.0"}, {"sortedcontainers": replacement})
    ensure(json.loads(updated) == {**pins, "sortedcontainers": replacement},
           "updating one package changed unrelated wheel identities")


def _wheel_tag_compatibility() -> None:
    minor = pyversion.supported_minor(corpus.find_root())
    cp = "cp" + minor.replace(".", "")
    newer = f"cp{int(cp[2:]) + 1}"
    arm = "aarch64-manylinux_2_39"
    amd = "x86_64-manylinux_2_39"

    def targets(tags: str, name: str = "hypothesis") -> set[str]:
        return dependency_python._wheel_targets(name, f"{name}-1.0-{tags}.whl", minor)

    ensure(targets(f"{cp}-{cp}-manylinux_2_39_aarch64") == {arm}, "rejected the exact ABI or glibc ceiling")
    ensure(targets(f"cp311.{newer}-abi3.abi3t-manylinux2014_aarch64.musllinux_1_1_x86_64") == {arm},
           "mixed tags lost an eligible combination or joined unrelated platform components")
    ensure(targets("py2.py3-none-manylinux2010_x86_64.manylinux2014_aarch64", "uv") == {amd, arm},
           "compressed platform tags did not cover both targets")
    ensure(targets(f"{cp}-{cp}.{cp}t-win_amd64") == {"x86_64-pc-windows-msvc"},
           "rejected a wheel advertising both CPython ABIs")
    for tags in (f"{cp}-{cp}t-win_arm64", f"{cp}-abi3t-win_amd64", f"{newer}-abi3-win_amd64",
                 "cp27-abi3-win_arm64", "cp311-abi3-manylinux_2_40_aarch64",
                 "cp311-abi3-manylinux_2_40_x86_64.musllinux_1_1_x86_64", "cp311-abi3-manylinux2010_aarch64"):
        ensure(not targets(tags), f"incompatible wheel counted towards a qualified platform: {tags}")
    for tags in ("py2-none-win_arm64", "py3-none-manylinux_2_40_aarch64", f"{cp}-{cp}t-win_amd64"):
        ensure(not targets(tags, "uv"), f"incompatible bootstrap tag accepted: {tags}")
    ensure(dependency_python._sarif_wheel_matches("pyyaml", f"pyyaml-1-{cp}-{cp}-manylinux2014_aarch64.whl", minor)
           and not dependency_python._sarif_wheel_matches(
               "pyyaml", f"pyyaml-1-{cp}-{cp}-manylinux_2_40_aarch64.whl", minor),
           "the SARIF reader selected a different ARM64 glibc range")


def _wheel_release_coverage() -> None:
    root = corpus.find_root()
    minor = pyversion.supported_minor(root)
    cp = "cp" + minor.replace(".", "")
    for name, tags, incompatible in (
        ("uv", "py3-none", "py3-none-manylinux_2_40_aarch64"),
        ("hypothesis", "cp311-abi3", f"{cp}-{cp}t-manylinux_2_39_aarch64"),
    ):
        releases: dict[str, list[dict[str, object]]] = {}
        for version, arm in (("1.1", f"{tags}-manylinux_2_39_aarch64"), ("1.2", incompatible)):
            releases[version] = [
                {"filename": f"{name}-{version}-{tag}.whl", "digests": {"sha256": "a" * 64},
                 "packagetype": "bdist_wheel", "upload_time_iso_8601": "2020-01-01T00:00:00Z"}
                for tag in (arm, f"{tags}-manylinux_2_39_x86_64", f"{tags}-win_arm64", f"{tags}-win_amd64")
            ]
        with patch.object(dependency_python, "get_json", return_value={"releases": releases}):
            if name == "uv":
                result = dependency_python._uv_release("1.0", "1.2", minor)
                ensure(result is not None and result[0] == "1.1", "uv selected an incompatible ARM64 wheel")
            else:
                release, _ = dependency_python._generator_release("1.0", minor, datetime.now(UTC))
                ensure(release == "1.1", "generator counted a free-threaded-only platform")
        pins = {name: {str(row["filename"]): "a" * 64 for row in releases["1.2"]}}
        with (patch.object(wheel_pins, "read", return_value=pins),
              patch.object(dependency_python, "get_json", return_value={"urls": releases["1.2"]}),
              raises(ValueError, msg=f"audit accepted incompatible {name} coverage with matching hashes")):
            dependency_python._verify_wheels(root, {name: "1.2"})


def _upgrade_rollback() -> None:
    owner = corpus.find_root()
    with tempfile.TemporaryDirectory(prefix="holdfast-wheel-upgrade-") as directory:
        root = Path(directory)
        originals = {}
        for name in (dependency_python.PROJECT, dependency_python.NOTICES, dependency_python.GENERATOR,
                     wheel_pins.INVENTORY):
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            originals[name] = (owner / name).read_bytes()
            (root / name).write_bytes(originals[name])
        old = dependency_python._generator_pins(root)
        release = "99.0.1"
        wheel = dependency_python._Wheel(f"hypothesis-{release}-cp311-abi3-win_arm64.whl", release, "a" * 64)
        current = dependency_python._Wheel("", old["sortedcontainers"], "")

        def replay(candidate: Path, args: list[str]) -> str:
            ensure(args == ["generated-tests"] and dependency_python._generator_pins(candidate)["hypothesis"] == release
                   and wheel_pins.read(candidate)["hypothesis"] == {wheel.filename: wheel.digest},
                   "campaign did not see the matching upgraded pin and wheel inventory")
            return '{"status":"incomplete"}'

        with (patch.object(dependency_python, "_generator_release", return_value=(release, [wheel])),
              patch.object(dependency_python, "_new_sarif_wheel", return_value=current),
              patch.object(dependency_python, "_generator_native", return_value=("LICENSE.txt", {"b" * 64})),
              patch.object(dependency_python, "osv", return_value={}),
              patch.object(dependency_python, "get_json", return_value={"info": {"requires_dist": ["sortedcontainers"]}}),
              patch.object(dependency_python, "_replay", side_effect=replay) as attempt,
              raises(ValueError, msg="unqualified campaign published an upgrade")):
            dependency_python._upgrade_generator(root, old)
        attempt.assert_called_once()
        ensure(all((root / name).read_bytes() == data for name, data in originals.items()),
               "failed replay retained a new wheel digest or package pin")


def _altered_wheel() -> None:
    uv = shutil.which("uv")
    if uv is None:
        raise RuntimeError("offline wheel verification needs uv")
    with tempfile.TemporaryDirectory(prefix="holdfast-wheel-") as directory:
        base = Path(directory)
        wheel = base / "fixture-1.0-py3-none-any.whl"
        with zipfile.ZipFile(wheel, "w") as archive:
            archive.writestr("fixture.py", "value = 1\n")
            archive.writestr("fixture-1.0.dist-info/METADATA", "Metadata-Version: 2.1\nName: fixture\nVersion: 1.0\n")
            archive.writestr("fixture-1.0.dist-info/WHEEL", "Wheel-Version: 1.0\nRoot-Is-Purelib: true\nTag: py3-none-any\n")
            archive.writestr("fixture-1.0.dist-info/RECORD", "")
        files = {wheel.name: hashlib.sha256(wheel.read_bytes()).hexdigest()}
        requirements = wheel_pins.requirements({"fixture": files}, {"fixture": "1.0"})

        def install(target: str) -> subprocess.CompletedProcess[str]:
            return subprocess.run([uv, "pip", "install", "--offline", "--no-cache", "--no-index",
                                   "--find-links", str(base), "--no-deps", "--no-build", "--require-hashes",
                                   "--python", sys.executable, "--target", str(base / target), "-r", "-"],
                                  cwd=base, input=requirements, text=True, capture_output=True, check=False, timeout=30)

        good = install("original")
        ensure(good.returncode == 0 and (base / "original/fixture.py").is_file(), f"valid wheel refused: {good.stderr}")
        with zipfile.ZipFile(wheel, "a") as archive:
            archive.writestr("changed.py", "value = 2\n")
        changed = install("changed")
        ensure(changed.returncode != 0 and "hash" in changed.stderr.lower() and not (base / "changed/fixture.py").exists(),
               f"modified wheel was not refused before installation: {changed.stderr}")


def cases() -> list[Case]:
    return [Case("CI installs the reviewed uv wheels", _bootstrap_requirements),
            Case("wheel audit and upgrades keep exact package identities", _wheel_inventory),
            Case("compressed wheel tags respect the standard ABI and glibc limits", _wheel_tag_compatibility),
            Case("audit and upgrades require usable wheels on every platform", _wheel_release_coverage),
            Case("unqualified campaign restores prior wheel and version pins", _upgrade_rollback),
            Case("offline installer refuses altered wheel bytes", _altered_wheel)]
