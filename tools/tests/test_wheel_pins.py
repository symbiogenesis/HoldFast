# SPDX-License-Identifier: Apache-2.0
"""The bootstrap and generated tests accept only reviewed wheel bytes."""

import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
import zipfile
from pathlib import Path
from unittest.mock import patch

from tests.harness import Case, ensure, raises
from toolchain import corpus, dependency_python, generated_tests, wheel_pins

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
            Case("unqualified campaign restores prior wheel and version pins", _upgrade_rollback),
            Case("offline installer refuses altered wheel bytes", _altered_wheel)]
