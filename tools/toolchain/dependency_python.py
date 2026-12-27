# SPDX-License-Identifier: Apache-2.0
"""Review the Python tool closure and regenerate its exact dependency lock."""

import ast
import io
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
import zipfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from datetime import UTC, datetime, timedelta
from importlib.metadata import PackageNotFoundError
from importlib.metadata import version as installed_version
from pathlib import Path
from typing import cast
from urllib.parse import quote, urlsplit

from toolchain import pyversion, wheel_pins
from toolchain.dependency_audit import OSV, Finding, get_bytes, get_json, osv
from toolchain.hashing import sha256_bytes

PYPI = "https://pypi.org"
CPYTHON = "https://www.python.org/api/v2/downloads/release/?is_published=true&pre_release=false"
PROJECT = Path(pyversion.PROJECT)
LOCK = Path("tools/uv.lock")
NOTICES = Path("THIRD-PARTY.md")
UV_BIN_DIR = Path("out/dependency-audit/uv/bin")
SARIF_READER = Path("tools/toolchain/sarif_reader.py")
SARIF_OWNER = Path("tools/toolchain/sarif.py")
GENERATOR = Path("tools/toolchain/generated_tests.py")
_GLIBC_MINOR = 39
_LINUX = f"manylinux_2_{_GLIBC_MINOR}"
TARGETS = {
    "aarch64-pc-windows-msvc": {"win_arm64"},
    "x86_64-pc-windows-msvc": {"win_amd64"},
    f"aarch64-{_LINUX}": {
        "manylinux2014_aarch64", *(f"manylinux_2_{n}_aarch64" for n in range(17, _GLIBC_MINOR + 1)),
    },
    f"x86_64-{_LINUX}": {
        "manylinux1_x86_64", "manylinux2010_x86_64", "manylinux2014_x86_64",
        *(f"manylinux_2_{n}_x86_64" for n in range(5, _GLIBC_MINOR + 1)),
    },
}
_STABLE = re.compile(r"(?:(\d+)!)?(\d+(?:\.\d+)*)(?:[.-]?post(\d+))?")
_EXACT = re.compile(r"([A-Za-z0-9_.-]+)==([A-Za-z0-9_.+!-]+)(?:\s*;.*)?")
_NOTICE_REFERENCES = {
    "markdown-it-py": r"`markdown-it-py` |executablebooks/markdown-it-py/blob/v",
    "mdurl": r"`mdurl` |pypi.org/project/mdurl/",
    "pygments": r"Pygments |pygments/pygments/blob/",
    "jsonschema": r"`jsonschema` |python-jsonschema/jsonschema/blob/v",
    "referencing": r"`referencing` |python-jsonschema/referencing/blob/v",
    "musil": r"`musil` |pypi.org/project/musil/",
    "pyelftools": r"`pyelftools` |eliben/pyelftools/blob/v",
    "tree-sitter": r"`tree-sitter` |pypi.org/project/tree-sitter/",
    "tree-sitter-c": r"`tree-sitter-c` |pypi.org/project/tree-sitter-c/",
    "uv": r"`uv` |astral-sh/uv/blob/",
    "zizmor": r"`zizmor` |zizmorcore/zizmor/blob/v",
    "hypothesis": r"pins Hypothesis\s+",
    "sortedcontainers": r"`sortedcontainers` ",
}


def _version_key(version: str) -> tuple[int, tuple[int, ...], int]:
    match = _STABLE.fullmatch(version)
    if match is None:
        raise ValueError(f"unsupported stable release version {version!r}")
    epoch, release, post = match.groups()
    components = [int(value) for value in release.split(".")]
    while len(components) > 1 and components[-1] == 0:
        components.pop()
    return int(epoch or 0), tuple(components), int(post) if post else -1


def _pypi(name: str, version: str = "") -> str:
    return f"{PYPI}/pypi/{quote(name)}/{quote(version) + '/' if version else ''}json"


def _object(value: object) -> dict[str, object]:
    if not isinstance(value, dict) or any(not isinstance(key, str) for key in value):
        raise ValueError("expected an object with string keys")
    return cast("dict[str, object]", value)


def _list(value: object) -> list[object]:
    if not isinstance(value, list):
        raise ValueError("expected a list")  # noqa: TRY004
    return cast("list[object]", value)


def _string(value: object) -> str:
    if not isinstance(value, str) or not value:
        raise ValueError("expected a nonempty string")
    return value


def _latest(name: str) -> tuple[str, str]:
    try:
        info = _object(get_json(_pypi(name)).get("info"))
        version = _string(info.get("version"))
        _version_key(version)
    except ValueError as error:
        return "", str(error)
    return version, ""


def _status(current: str, latest: str, *, manual: bool = False) -> str:
    try:
        selected, upstream = _version_key(current), _version_key(latest)
    except ValueError:
        return "manual"
    if selected == upstream:
        return "current"
    return "manual" if manual or selected > upstream else "outdated"


def _literal(path: Path, name: str) -> object:
    for statement in ast.parse(path.read_text(encoding="utf-8")).body:
        if isinstance(statement, ast.AnnAssign):
            targets = (statement.target,)
        elif isinstance(statement, ast.Assign):
            targets = tuple(statement.targets)
        else:
            continue
        if statement.value is not None and any(isinstance(target, ast.Name) and target.id == name
                                               for target in targets):
            return ast.literal_eval(statement.value)
    raise ValueError(f"{path.name} does not declare {name}")


def _qualification_pins(root: Path) -> dict[str, str]:
    pins = _generator_pins(root)
    sarif = root / SARIF_READER
    if re.search(r"(?m)^BUNDLED_PYTHON = ", sarif.read_text(encoding="utf-8")):
        pins.update({name: _string(version) for name, version in _object(_literal(sarif, "BUNDLED_PYTHON")).items()})
    for name, wheel in _sarif_pins(root).items():
        version = wheel.version
        if name in pins and pins[name] != version:
            raise ValueError(f"multiple qualification versions for {name}")
        pins[name] = version
    return pins


def _generator_pins(root: Path) -> dict[str, str]:
    generator = _object(_literal(root / GENERATOR, "CANDIDATE_VERSIONS"))
    return {name: _string(version) for name, version in generator.items()}


def _sarif_schema(root: Path) -> tuple[str, str, bytes]:
    owner = root / SARIF_OWNER
    source = _string(_literal(owner, "SCHEMA_URI"))
    pin = _string(_literal(owner, "SCHEMA_SHA256"))
    limit = _literal(owner, "MAX_SCHEMA_BYTES")
    if not isinstance(limit, int) or not 0 < limit <= 4_000_000:
        raise ValueError("SARIF schema owner does not declare a bounded schema size")
    return source, pin, get_bytes(source, limit=limit)


def _sarif_schema_review(root: Path) -> Finding:
    name = "OASIS SARIF schema"
    try:
        source, pin, data = _sarif_schema(root)
    except (OSError, ValueError) as error:
        return Finding("protocol", name, "", "", "error", SARIF_OWNER.as_posix(), str(error))
    observed = sha256_bytes(data)
    if pin != observed:
        return Finding("protocol", name, pin, observed, "error", source,
                       "The official schema bytes changed. Review the standard and replay the independent reader.")
    return Finding("protocol", name, pin, observed, "current", source,
                   "The official schema bytes match the pinned SHA-256.")


def _locked(root: Path) -> dict[str, str]:
    document = tomllib.loads((root / LOCK).read_text(encoding="utf-8"))
    result: dict[str, str] = {}
    for item in _list(document.get("package")):
        package = _object(item)
        source = _object(package.get("source"))
        if source.get("virtual") == ".":
            continue
        name, version = _string(package.get("name")), _string(package.get("version"))
        if source.get("registry") != f"{PYPI}/simple" or name in result:
            raise ValueError(f"unhandled Python lock source or platform fork for {name}")
        result[name] = version
    return result


def _declared(project: str) -> dict[str, str]:
    data = tomllib.loads(project)
    main = _object(data.get("project"))
    groups = _object(data.get("dependency-groups", {}))
    extras = _object(main.get("optional-dependencies", {}))
    direct: dict[str, str] = {}
    for entries in [main.get("dependencies", []), *extras.values(), *groups.values()]:
        for entry in _list(entries):
            match = _EXACT.fullmatch(_string(entry))
            if match is None:
                raise ValueError(f"unexpected non-exact Python dependency declaration: {entry!r}")
            name, version = match.groups()
            if name in direct and direct[name] != version:
                raise ValueError(f"conflicting direct Python pins for {name}")
            direct[name] = version
    return direct


def _rewrite_pin(project: str, name: str, old: str, new: str) -> str:
    match = re.compile(rf"(?P<quote>['\"]){re.escape(name)}=={re.escape(old)}(?=\s*['\";])")
    value, count = match.subn(lambda found: found["quote"] + name + new, project)
    if not count:
        raise ValueError(f"could not locate the exact Python pin for {name}")
    return value


def _uv_pin(project: str) -> str:
    data = tomllib.loads(project)
    policy = _object(_object(data.get("tool")).get("uv"))
    version = _string(policy.get("required-version"))
    if not version.startswith("=="):
        raise ValueError("tool.uv.required-version needs an exact Python tool pin")
    return version[2:]


def _runtime(root: Path) -> list[Finding]:
    source = "https://www.python.org/downloads/"
    selected = pyversion.supported_minor(root)
    running = platform.python_version()
    try:
        releases = _list(json.loads(get_bytes(CPYTHON)))
        versions = [_string(entry.get("name")).removeprefix("Python ") for raw in releases
                    if (entry := _object(raw)).get("is_published") and not entry.get("pre_release")]
        stable = [version for version in versions if _STABLE.fullmatch(version)]
        newest = max(stable, key=_version_key)
        branch = max((version for version in stable if version.startswith(f"{selected}.")),
                     default="", key=_version_key)
    except (OSError, ValueError) as error:
        return [Finding("python", "CPython", selected, "", "error", source, str(error))]
    minor_status = "current" if newest.rsplit(".", 1)[0] == selected else "manual"
    patch_status = _status(running, branch, manual=True) if branch else "manual"
    return [Finding("python", "CPython minor requirement", selected, newest, minor_status, source,
                    "The manifest pins one release across CI, Windows and WSL."),
            Finding("python", "CPython running interpreter", running, branch, patch_status, source,
                    "The running interpreter must match project.requires-python.")]


def _pip() -> Finding:
    latest, error = _latest("pip")
    try:
        running = installed_version("pip")
    except PackageNotFoundError:
        running = ""
    status = "error" if error else (_status(running, latest, manual=True) if running else "ambient")
    return Finding("python", "pip bootstrap", running, latest, status, f"{PYPI}/project/pip/",
                   error or "CI uses pip from its selected interpreter.")


def _uv_environment() -> dict[str, str]:
    return {key: value for key, value in os.environ.items()
            if not key.upper().startswith("UV_") and key.upper() != "VIRTUAL_ENV"}


def _invoke(uv: str | Path, args: list[str], *, cwd: Path, input_text: str | None = None,
            timeout: int = 120) -> subprocess.CompletedProcess[str]:
    return subprocess.run([str(uv), *args], cwd=cwd, env=_uv_environment(), input=input_text,
                          stdin=subprocess.DEVNULL if input_text is None else None,
                          capture_output=True, text=True, encoding="utf-8", errors="replace",
                          timeout=timeout, check=False)


def _require(uv: str | Path, args: list[str], *, cwd: Path, input_text: str | None = None) -> str:
    result = _invoke(uv, args, cwd=cwd, input_text=input_text)
    if result.returncode != 0:
        raise ValueError(f"uv {args[0]} exited {result.returncode}: "
                         f"{(result.stderr or result.stdout).strip()[-1400:]}")
    return result.stdout


def _audit_records(result: subprocess.CompletedProcess[str], expected: int) -> list[Finding]:
    report = _object(json.loads(result.stdout))
    summary = _object(report["summary"])
    vulnerabilities = _list(report["vulnerabilities"])
    adverse = _list(report["adverse_statuses"])
    count = summary["audited_packages"]
    if (not isinstance(count, int) or count < expected
            or not (vulnerabilities or adverse or result.returncode == 0)):
        raise ValueError("uv did not confirm coverage of every locked Python package")
    return [Finding("python", "locked Python advisory scan", str(count), "", "current", OSV,
                    f"{len(vulnerabilities)} vulnerability records, {len(adverse)} adverse statuses."),
            *(Finding("python", "locked Python advisory", "", "", "security", OSV,
                      json.dumps(record, sort_keys=True)) for record in [*vulnerabilities, *adverse])]


def _check_lock(uv: str | Path, root: Path) -> list[Finding]:
    result = _invoke(uv, ["audit", "--project", "tools", "--locked", "--no-build",
                          "--no-python-downloads", "--output-format", "json",
                          "--preview-features", "audit-command,json-output"], cwd=root)
    try:
        return _audit_records(result, len(_locked(root)))
    except (KeyError, ValueError) as error:
        detail = (result.stderr or result.stdout).strip()[-1600:]
        raise ValueError(f"locked uv audit did not complete ({error}): {detail}") from error


def _external_advisories(pins: dict[str, str]) -> list[Finding]:
    try:
        advisories = osv("PyPI", sorted(pins.items()))
    except ValueError as error:
        return [Finding("python", "external Python advisory scan", "", "", "error", OSV, str(error))]
    return [Finding("python", name, version, "", "security", f"https://osv.dev/vulnerability/{record}")
            for (name, version), records in advisories.items() for record in records]


def _license_claim(name: str, version: str) -> str:
    metadata = _object(get_json(_pypi(name, version)).get("info"))
    for field in ("license_expression", "license"):
        if isinstance(value := metadata.get(field), str) and value.strip():
            return value.strip()
    return ", ".join(sorted(classifier for classifier in _list(metadata.get("classifiers"))
                            if isinstance(classifier, str) and classifier.startswith("License :: ")))


def _notice_updates(notices: str, changes: dict[str, tuple[str, str]]) -> str:
    for name, (old, new) in changes.items():
        if name not in _NOTICE_REFERENCES:
            continue
        pattern = re.compile(rf"({_NOTICE_REFERENCES[name]}){re.escape(old)}(?![.\d])")
        notices, count = pattern.subn(rf"\g<1>{new}", notices)
        if count == 0:
            raise ValueError(f"could not find the recorded license and version for {name}")
    return notices


def validation_uv(root: Path) -> Path | None:
    """Return the isolated uv executable when the staged bootstrap pin changed."""
    executable = _uv_executable(root)
    stamp = executable.parent.parent / ".version"
    if (executable.is_file() and stamp.is_file()
            and stamp.read_text(encoding="ascii").strip() == _uv_pin((root / PROJECT).read_text(encoding="utf-8"))):
        return executable
    return None


def _uv_executable(root: Path) -> Path:
    return root / UV_BIN_DIR / ("uv.exe" if sys.platform == "win32" else "uv")


def _eligible_wheel(wheel: dict[str, object], cutoff: datetime) -> bool:
    if wheel.get("packagetype") != "bdist_wheel" or wheel.get("yanked"):
        return False
    uploaded = datetime.fromisoformat(_string(wheel.get("upload_time_iso_8601")))
    if uploaded.tzinfo is None:
        raise ValueError("PyPI wheel upload time must include a UTC offset")
    return uploaded <= cutoff


def _wheel_targets(name: str, filename: str, minor: str) -> set[str]:
    """Match the compressed tag sets against standard CPython on each qualified platform."""
    parts = filename.removesuffix(".whl").rsplit("-", 3)
    if not filename.endswith(".whl") or len(parts) != 4:
        return set()
    interpreters, abis, platforms = (set(field.split(".")) for field in parts[1:])
    version = int(minor.split(".")[1])
    exact = f"cp3{version}"
    if name == "uv":
        # The bootstrap executable ships in Python 3 wheels without a CPython extension.
        compatible = "none" in abis and ("py3" in interpreters or exact in interpreters
                                         or any(f"py3{n}" in interpreters for n in range(version + 1)))
    else:
        compatible = exact in interpreters and exact in abis
        if name == "hypothesis" and "abi3" in abis:
            compatible |= any(f"cp3{n}" in interpreters for n in range(2, version + 1))
    if not compatible:
        return set()
    return {target for target, tags in TARGETS.items() if tags & platforms}


def _uv_release(current: str, latest: str, minor: str) -> tuple[str, dict[str, object], dict[str, str]] | None:
    if _status(current, latest) != "outdated":
        return None
    cutoff = datetime.now(UTC) - timedelta(days=3)
    releases = _object(get_json(_pypi("uv")).get("releases"))
    for version in sorted((version for version in releases if _STABLE.fullmatch(version)),
                          key=_version_key, reverse=True):
        if _version_key(version) <= _version_key(current):
            return None
        wheels = [_object(file) for file in _list(releases[version])]
        approved: dict[str, dict[str, object]] = {}
        digests: dict[str, str] = {}
        for wheel in wheels:
            if _eligible_wheel(wheel, cutoff) and (targets := _wheel_targets("uv", _string(wheel.get("filename")), minor)):
                pin = _wheel_record(version, wheel)
                for target in targets:
                    approved[target] = wheel
                digests[pin.filename] = pin.digest
        if approved.keys() >= TARGETS.keys():
            machine = platform.machine().lower()
            host = ("aarch64" if machine in {"aarch64", "arm64"} else
                    "x86_64" if machine in {"amd64", "x86_64"} else machine)
            target = f"{host}-pc-windows-msvc" if sys.platform == "win32" else f"{host}-{_LINUX}"
            if target not in approved:
                raise ValueError(f"the audit has no uv bootstrap wheel policy for {sys.platform}/{machine}")
            return version, approved[target], digests
    return None


def _stage_uv(root: Path, uv: str, version: str, wheel: dict[str, object]) -> Path:
    url = _string(wheel.get("url"))
    digest = _string(_object(wheel.get("digests")).get("sha256"))
    if urlsplit(url).hostname != "files.pythonhosted.org" or not re.fullmatch(r"[0-9a-f]{64}", digest):
        raise ValueError("invalid PyPI uv wheel location or hash")
    _require(uv, ["pip", "install", "--no-config", "--no-deps", "--no-build", "--require-hashes",
                  "--target", str((root / UV_BIN_DIR).parent), "-r", "-"], cwd=root,
             input_text=f"uv @ {url} --hash=sha256:{digest}\n")
    executable = _uv_executable(root)
    if not executable.is_file() or _require(executable, ["--version"], cwd=root).split()[:2] != ["uv", version]:
        raise ValueError(f"could not provision isolated uv {version}")
    (executable.parent.parent / ".version").write_text(version, encoding="ascii")
    return executable


def _change_lock(root: Path, scratch: Path, uv: str | Path, original: str,
                 old_lock: dict[str, str], latest_uv: str, base_audit: list[Finding],
                 *, change_uv: bool, keep: frozenset[str]) -> dict[str, tuple[str, str]]:
    project, lock = scratch / PROJECT, scratch / LOCK
    project.parent.mkdir()
    shutil.copyfile(root / LOCK, lock)
    previous_uv = _uv_pin(original)
    selected_uv = previous_uv
    bootstrap_pins: bytes | None = None
    if (change_uv and isinstance(uv, str)
            and (release := _uv_release(previous_uv, latest_uv, pyversion.supported_minor(root))) is not None):
        selected_uv, wheel, digests = release
        if _license_claim("uv", previous_uv) != _license_claim("uv", selected_uv):
            raise ValueError("uv revision requires a license review")
        bootstrap_pins = _updated_wheels(root, {"uv": selected_uv}, {"uv": digests})
        uv = _stage_uv(scratch, uv, selected_uv, wheel)
        original = original.replace(f'required-version = "=={previous_uv}"',
                                    f'required-version = "=={selected_uv}"')

    direct = {name: version for name, version in _declared(original).items() if name not in keep}
    candidate = original
    for name, version in direct.items():
        candidate = _rewrite_pin(candidate, name, version, f">={version}")
    project.write_text(candidate, encoding="utf-8", newline="\n")
    solve = ["lock", "--project", "tools", "--no-build", "--no-python-downloads",
             "--python", sys.executable]
    _require(uv, [*solve, "--prerelease", "disallow", "--upgrade"], cwd=scratch)
    updated = _locked(scratch)
    candidate = original
    for name, version in direct.items():
        if updated[name] != version:
            candidate = _rewrite_pin(candidate, name, version, f"=={updated[name]}")
    project.write_text(candidate, encoding="utf-8", newline="\n")
    _require(uv, solve, cwd=scratch)
    updated = _locked(scratch)
    changes = {name: (old_lock[name], new) for name, new in updated.items()
               if name in old_lock and new != old_lock[name]}
    if selected_uv != previous_uv:
        changes["uv"] = previous_uv, selected_uv
    if not changes and set(old_lock) == set(updated):
        return {}
    if added := sorted(set(updated) - set(old_lock)):
        raise ValueError(f"new Python packages need an incorporation and license review: {', '.join(added)}")
    for name, (old, new) in changes.items():
        if name != "uv" and (not (claim := _license_claim(name, old)) or _license_claim(name, new) != claim):
            raise ValueError(f"{name} {new} needs a license review")
        if _version_key(new) < _version_key(old):
            raise ValueError(f"upgrading this lock would downgrade {name} from {old} to {new}")

    for target in TARGETS:
        _require(uv, ["sync", "--project", "tools", "--locked", "--dry-run", "--no-build", "--all-groups",
                      "--all-extras", "--no-python-downloads", "--python", sys.executable,
                      "--python-platform", target], cwd=scratch)
    audited = _check_lock(uv, scratch)
    known = {finding.detail for finding in base_audit if finding.status == "security"}
    if any(finding.status == "security" and finding.detail not in known for finding in audited):
        raise ValueError("new lock would introduce a Python advisory or adverse project status")
    notices = _notice_updates((root / NOTICES).read_text(encoding="utf-8"), changes)
    if selected_uv != previous_uv:
        target = (root / UV_BIN_DIR).parent
        if not target.exists():
            shutil.copytree((scratch / UV_BIN_DIR).parent, target)
        elif _uv_executable(root).read_bytes() != _uv_executable(scratch).read_bytes():
            raise ValueError("staged uv candidate changed during validation")
    if bootstrap_pins is not None:
        (root / wheel_pins.INVENTORY).write_bytes(bootstrap_pins)
    for path, data in ((PROJECT, project.read_bytes()), (LOCK, lock.read_bytes()),
                       (NOTICES, notices.encode("utf-8"))):
        (root / path).write_bytes(data)
    return changes


def _upgrade(root: Path, uv: str, project: str, locked: dict[str, str], latest_uv: str,
             base_audit: list[Finding], *, keep: frozenset[str]) -> tuple[dict[str, tuple[str, str]], list[Finding]]:
    findings: list[Finding] = []
    modes = (True, False) if "uv" not in keep and _status(_uv_pin(project), latest_uv) == "outdated" else (False,)
    for change_uv in modes:
        try:
            with tempfile.TemporaryDirectory(prefix="holdfast-python-lock-") as directory:
                changes = _change_lock(root, Path(directory), uv, project, locked, latest_uv,
                                       base_audit, change_uv=change_uv, keep=keep)
        except (OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
            if change_uv:
                findings.append(Finding("python", "uv bootstrap upgrade", _uv_pin(project), latest_uv,
                                        "manual", f"{PYPI}/project/uv/", str(error)))
                continue
            findings.append(Finding("python", "Python lock upgrade", "", "", "manual", PYPI, str(error)))
            return {}, findings
        else:
            return changes, findings
    return {}, findings


@dataclass(frozen=True)
class _Wheel:
    filename: str
    version: str
    digest: str


def _sarif_pins(root: Path) -> dict[str, _Wheel]:
    pins: dict[str, _Wheel] = {}
    for filename, digest in _object(_literal(root / SARIF_READER, "WHEEL_PINS")).items():
        distribution, version, _tags = filename.split("-", 2)
        pins[distribution.replace("_", "-").lower()] = _Wheel(filename, version, _string(digest))
    return pins


def _wheel_record(version: str, entry: dict[str, object]) -> _Wheel:
    filename = _string(entry.get("filename"))
    digest = _string(_object(entry.get("digests")).get("sha256"))
    if re.fullmatch(r"[A-Za-z0-9_.+-]+\.whl", filename) is None or re.fullmatch(r"[0-9a-f]{64}", digest) is None:
        raise ValueError(f"invalid wheel filename or hash for {filename!r}")
    return _Wheel(filename, version, digest)


def _updated_wheels(root: Path, changed: dict[str, str], replacements: wheel_pins.Inventory) -> bytes:
    inventory = wheel_pins.read(root)
    for name in changed:
        inventory[name] = replacements[name]
    wheel_pins.requirements(inventory, changed)
    return (json.dumps(inventory, indent=2, sort_keys=True) + "\n").encode()


def _verify_wheels(root: Path, versions: dict[str, str]) -> Finding:
    inventory = wheel_pins.read(root)
    wheel_pins.requirements(inventory, versions)
    minor = pyversion.supported_minor(root)
    count = 0
    for name, version in versions.items():
        records = _list(get_json(_pypi(name, version)).get("urls"))
        hashes: dict[str, str] = {}
        for record in records:
            row = _object(record)
            if row.get("packagetype") == "bdist_wheel" and not row.get("yanked"):
                pin = _wheel_record(version, row)
                hashes[pin.filename] = pin.digest
        files = inventory[name]
        for filename, digest in files.items():
            if hashes.get(filename) != digest:
                raise ValueError(f"PyPI does not corroborate the reviewed wheel {filename}")
        if name == "sortedcontainers":
            if not all(_sarif_wheel_matches(name, filename, minor) for filename in files):
                raise ValueError("sortedcontainers needs a universal wheel")
        else:
            targets: set[str] = set()
            for filename in files:
                if not (supported := _wheel_targets(name, filename, minor)):
                    raise ValueError(f"unsupported wheel for {name}: {filename}")
                targets.update(supported)
            if targets != TARGETS.keys():
                raise ValueError(f"missing wheel targets for {name}")
        count += len(files)
    return Finding("python", "bootstrap and generator wheels", str(count), "", "current",
                   wheel_pins.INVENTORY.as_posix(), "Reviewed filenames and SHA-256 digests match PyPI.")


def _sarif_wheel_matches(name: str, filename: str, minor: str) -> bool:
    if name == "pyyaml":
        return f"aarch64-{_LINUX}" in _wheel_targets(name, filename, minor)
    python_tag, abi, platform_tag = filename.removesuffix(".whl").rsplit("-", 3)[-3:]
    return "py3" in python_tag.split(".") and (abi, platform_tag) == ("none", "any")


def _new_sarif_wheel(name: str, current: _Wheel, minor: str) -> _Wheel:
    cutoff = datetime.now(UTC) - timedelta(days=3)
    releases = _object(get_json(_pypi(name)).get("releases"))
    for version in sorted((version for version in releases if _STABLE.fullmatch(version)),
                          key=_version_key, reverse=True):
        if _version_key(version) <= _version_key(current.version):
            break
        for item in _list(releases[version]):
            wheel = _object(item)
            if (_eligible_wheel(wheel, cutoff)
                    and _sarif_wheel_matches(name, _string(wheel.get("filename")), minor)):
                return _wheel_record(version, wheel)
    return current


def _wheel_bytes(name: str, wheel: _Wheel, limit: int) -> bytes:
    for item in _list(get_json(_pypi(name, wheel.version)).get("urls")):
        entry = _object(item)
        if entry.get("filename") != wheel.filename:
            continue
        url = _string(entry.get("url"))
        if urlsplit(url).hostname != "files.pythonhosted.org" or _wheel_record(wheel.version, entry) != wheel:
            raise ValueError(f"PyPI does not corroborate {wheel.filename}")
        data = get_bytes(url, limit=limit)
        if sha256_bytes(data) != wheel.digest:
            raise ValueError(f"wheel digest mismatch for {wheel.filename}")
        return data
    raise ValueError(f"PyPI no longer supplies {wheel.filename}")


def _zip_member(wheel: zipfile.ZipFile, name: str) -> bytes:
    member = wheel.getinfo(name)
    if member.file_size > 128_000:
        raise ValueError(f"wheel license member is too large: {name}")
    return wheel.read(member).replace(b"\r\n", b"\n").strip()


def _wheel_license(raw: bytes) -> bytes:
    with zipfile.ZipFile(io.BytesIO(raw)) as wheel:
        files = [name for name in wheel.namelist() if ".dist-info/" in name and name.rsplit("/", 1)[-1] == "LICENSE"]
        if len(files) != 1:
            raise ValueError("the selected SARIF wheel must have one identifiable LICENSE member")
        return _zip_member(wheel, files[0])


def _ply_terms(wheel: zipfile.ZipFile, name: str) -> bytes:
    with wheel.open(name) as code:
        lines = code.read(16_000).splitlines()
    first_code = next((index for index, line in enumerate(lines) if line and not line.startswith(b"#")), len(lines))
    return b"\n".join(lines[:first_code])


def _bundled_ply(bodies: dict[str, bytes], previous_syntax: bytes) -> str:
    with zipfile.ZipFile(io.BytesIO(bodies["jsonpath-ng"])) as jsonpath:
        if "jsonpath_ng/_ply/lex.py" not in jsonpath.namelist():
            return ""
        wheels = bodies.get("ply", previous_syntax)
        prefix = "ply" if "ply" in bodies else "jsonpath_ng/_ply"
        with zipfile.ZipFile(io.BytesIO(wheels)) as old:
            for module in ("lex.py", "yacc.py"):
                if _ply_terms(old, f"{prefix}/{module}") != _ply_terms(jsonpath, f"jsonpath_ng/_ply/{module}"):
                    raise ValueError("bundled PLY has changed license headers")
        initializer = _zip_member(jsonpath, "jsonpath_ng/_ply/__init__.py").decode("utf-8")
        version = re.search(r"(?m)^__version__\s*=\s*['\"]([\d.]+)['\"]", initializer)
        if version is None:
            raise ValueError("bundled PLY did not declare a release version")
        return _string(version.group(1))


def _sarif_notices(notices: str, wheels: dict[str, _Wheel], bundled_ply: str) -> str:
    start = "The optional [pure batch SARIF qualification]"
    end = "\n\nThe schema input is the official"
    beginning, middle, tail = notices.partition(start)
    _previous, separator, remainder = tail.partition(end)
    if not (middle and separator):
        raise ValueError("SARIF reader notice section has changed")
    reader, syntax, yaml = (wheels[name] for name in ("sarif-tools", "jsonpath-ng", "pyyaml"))
    ply = (f"The `jsonpath-ng` wheel includes PLY {bundled_ply}. Its `lex.py` and `yacc.py`\n"
           if bundled_ply else f"The PLY {wheels['ply'].version} wheel's `lex.py` and `yacc.py`\n")
    descriptions = (
        f"{start}(docs/tooling/tooling-protocols.md#qualified-pure-batch-sarif)\n"
        f"uses the external `sarif-tools` {reader.version} importer. Its wheel license specifies MIT,\n"
        "copyright Microsoft Corporation. Qualification imports its reader API with\n"
        f"`jsonpath-ng` {syntax.version} (Apache-2.0) and PyYAML {yaml.version} (MIT, copyright\n"
        "2017–2021 Ingy döt Net and 2006–2016 Kirill Simonov).\n"
        f"{ply}carry the three-clause BSD license, copyright 2001–2018 David M. Beazley\n"
        "(Dabeaz LLC).\n"
        "The isolated process reads the pinned wheel ZIPs directly. The PyYAML\n"
        "wheel's native extension and the reader's report-export dependencies are\n"
        "outside the exercised pure-Python closure.\n\n"
        "| External wheel | SHA-256 |\n| --- | --- |\n"
        + "\n".join(f"| `{wheel.filename}` | `{wheel.digest}` |" for wheel in wheels.values())
    )
    links = (
        f"[Reader license](https://github.com/microsoft/sarif-tools/blob/v{reader.version}/LICENSE) · "
        f"[jsonpath-ng release]({PYPI}/project/jsonpath-ng/{syntax.version}/) · "
        f"[PyYAML release]({PYPI}/project/PyYAML/{yaml.version}/)\n\n"
    )
    return beginning + descriptions.replace("\n\n| External wheel", f"\n\n{links}| External wheel", 1) + end + remainder


def _sarif_source(source: str, wheels: dict[str, _Wheel], bundled_ply: str) -> str:
    replacement = "WHEEL_PINS = {\n" + "".join(
        f'    "{wheel.filename}":\n        "{wheel.digest}",\n' for wheel in wheels.values()
    ) + "}\n"
    included = {"ply": bundled_ply} if bundled_ply else {}
    replacement += f"BUNDLED_PYTHON = {json.dumps(included)}\n"
    updated, count = re.subn(r"(?ms)^WHEEL_PINS = \{\n.*?^\}\n(?:BUNDLED_PYTHON = [^\n]+\n)?", replacement, source)
    reader = wheels["sarif-tools"].version
    updated, identities = re.subn(r'("name": "sarif-tools", "version": ")[^"\n]+"', rf'\g<1>{reader}"', updated)
    if count != 1 or identities != 1:
        raise ValueError("SARIF reader wheel declaration or identity has changed shape")
    if '"bundled": BUNDLED_PYTHON,' not in updated:
        updated, count = re.subn(r'("wheels": hashes,\n)', r'\g<1>            "bundled": BUNDLED_PYTHON,\n', updated)
        if count != 1:
            raise ValueError("SARIF reader identity has changed shape")
    return updated


def _replay_sarif(root: Path, scratch: Path, bodies: dict[str, bytes], wheels: dict[str, _Wheel],
                  *, bundled_ply: str) -> None:
    for name, wheel in wheels.items():
        (scratch / wheel.filename).write_bytes(bodies[name])
    schema = scratch / "sarif-schema.json"
    _, _, schema_bytes = _sarif_schema(root)
    schema.write_bytes(schema_bytes)
    receipt = scratch / "reader.json"
    path = root / SARIF_READER
    original = path.read_bytes()
    new = _sarif_source(original.decode("utf-8"), wheels, bundled_ply)
    notices = _sarif_notices((root / NOTICES).read_text(encoding="utf-8"), wheels, bundled_ply)
    path.write_text(new, encoding="utf-8", newline="\n")
    qualified = False
    try:
        _replay(root, ["sarif-qualify-reader", "--reader-directory", str(scratch),
                       "--schema", str(schema), "--output", str(receipt)])
        if not receipt.is_file():
            raise ValueError("the independent SARIF reader did not publish its replay report")
        (root / NOTICES).write_text(notices, encoding="utf-8", newline="\n")
        qualified = True
    finally:
        if not qualified:
            path.write_bytes(original)


def _upgrade_sarif(root: Path, old: dict[str, _Wheel]) -> dict[str, str]:
    minor = pyversion.supported_minor(root)
    selected = {name: _new_sarif_wheel(name, wheel, minor) for name, wheel in old.items()}
    changed = {name: wheel.version for name, wheel in selected.items() if wheel != old[name]}
    if not changed:
        return {}
    limit = _literal(root / SARIF_READER, "MAX_WHEEL_BYTES")
    if not isinstance(limit, int) or not 0 < limit <= 4_000_000:
        raise ValueError("SARIF reader does not specify a bounded wheel size")
    bodies = {name: _wheel_bytes(name, wheel, limit) for name, wheel in selected.items()}
    previous = {name: _wheel_bytes(name, old[name], limit) for name in changed}
    for name, body in previous.items():
        if _wheel_license(bodies[name]) != _wheel_license(body):
            raise ValueError(f"the selected {name} wheel has a changed license")
    bundled_ply = _bundled_ply(bodies, previous.get("jsonpath-ng", bodies["jsonpath-ng"]))
    if bundled_ply and "ply" in selected:
        selected.pop("ply")
        changed["ply"] = f"{bundled_ply} bundled in jsonpath-ng"
    versions = [(name, wheel.version) for name, wheel in selected.items()]
    if bundled_ply:
        versions.append(("ply", bundled_ply))
    if any(osv("PyPI", versions).values()):
        raise ValueError("the selected SARIF reader closure has a known advisory")
    with tempfile.TemporaryDirectory(prefix="holdfast-sarif-wheel-upgrade-") as directory:
        _replay_sarif(root, Path(directory), bodies, selected, bundled_ply=bundled_ply)
    return changed


def _replay(root: Path, args: list[str]) -> str:
    environment = os.environ.copy()
    if (uv := validation_uv(root)) is not None:
        environment["PATH"] = str(uv.parent) + os.pathsep + environment.get("PATH", "")
    check = subprocess.run([sys.executable, "tools/run.py", "holdfast", *args], cwd=root, env=environment,
                           stdin=subprocess.DEVNULL, check=False, capture_output=True,
                           encoding="utf-8", errors="replace", timeout=240)
    if check.returncode:
        raise ValueError(f"{args[0]} replay failed: {(check.stderr or check.stdout).strip()[-1400:]}")
    return check.stdout


def _generator_release(current: str, minor: str, cutoff: datetime) -> tuple[str, list[_Wheel]]:
    releases = _object(get_json(_pypi("hypothesis")).get("releases"))
    for version in sorted((version for version in releases if _STABLE.fullmatch(version)),
                          key=_version_key, reverse=True):
        if _version_key(version) < _version_key(current):
            break
        targets: set[str] = set()
        wheels: list[_Wheel] = []
        for item in _list(releases[version]):
            row = _object(item)
            if _eligible_wheel(row, cutoff) and (supported := _wheel_targets("hypothesis", _string(row.get("filename")), minor)):
                targets.update(supported)
                wheels.append(_wheel_record(version, row))
        if targets >= TARGETS.keys():
            return version, wheels
    raise ValueError("no Hypothesis release has cooled-down binary wheels for every qualified target")


def _generator_native(wheels: list[_Wheel], license_sha256: str) -> tuple[str, set[str]]:
    licenses: set[str] = set()
    native: set[str] = set()
    for pin in wheels:
        raw = _wheel_bytes("hypothesis", pin, 8_000_000)
        with zipfile.ZipFile(io.BytesIO(raw)) as wheel:
            license_path = f"hypothesis-{pin.version}.dist-info/licenses/LICENSE.txt"
            license_body = _zip_member(wheel, license_path)
            # The campaign hashes the exact member bytes, with their recorded trailing newline.
            if not license_body or sha256_bytes(wheel.read(license_path)) != license_sha256:
                raise ValueError(f"{pin.filename} has changed license text")
            licenses.add(license_path)
            artifacts = [entry for entry in wheel.infolist() if entry.filename.startswith("hypothesis/_native")
                         and entry.filename.endswith((".pyd", ".so"))]
            if not artifacts or any(entry.file_size > 16_000_000 for entry in artifacts):
                raise ValueError(f"{pin.filename} has no bounded native extension")
            native.update(sha256_bytes(wheel.read(entry)) for entry in artifacts)
    if len(licenses) != 1:
        raise ValueError("Hypothesis wheel license paths disagree")
    return licenses.pop(), native


def _generator_source(source: str, old: dict[str, str], selected: dict[str, str], cutoff: datetime,
                      licenses: dict[str, tuple[str, str]], native: set[str]) -> str:
    for name, pinned in old.items():
        source = re.sub(rf"(?<={name}==){re.escape(pinned)}(?![.\d])", selected[name], source)
        source = re.sub(rf'("{name}": "){re.escape(pinned)}"', rf'\g<1>{selected[name]}"', source)
    formatted_cutoff = cutoff.isoformat(timespec="seconds").replace("+00:00", "Z")
    source, cutoff_count = re.subn(r'(?m)^COOLDOWN_CUTOFF = "[^"\n]+"$',
                                   f'COOLDOWN_CUTOFF = "{formatted_cutoff}"', source)
    terms = "".join(f'    "{name}": (\n        "{path}",\n        "{digest}",\n    ),\n'
                    for name, (path, digest) in licenses.items())
    source, terms_count = re.subn(r"(?ms)^(EXPECTED_LICENSE_SHA256: [^\n]+ = \{\n).*?^\}\n",
                                   rf"\g<1>{terms}}}\n", source)
    binaries = "".join(f'    "{digest}",\n' for digest in sorted(native))
    source, native_count = re.subn(r"(?ms)^(EXPECTED_NATIVE_SHA256: [^\n]+ = frozenset\(\{\n).*?^\}\)\n",
                                    rf"\g<1>{binaries}}})\n", source)
    if (cutoff_count, terms_count, native_count) != (1, 1, 1):
        raise ValueError("Hypothesis campaign declaration has changed shape")
    return source


def _upgrade_generator(root: Path, old: dict[str, str]) -> dict[str, str]:
    path = root / GENERATOR
    minor = pyversion.supported_minor(root)
    cutoff = (datetime.now(UTC) - timedelta(days=3)).replace(microsecond=0)
    latest, wheels = _generator_release(old["hypothesis"], minor, cutoff)
    sortedcontainers = _new_sarif_wheel("sortedcontainers", _Wheel("", old["sortedcontainers"], ""), minor)
    selected = {"hypothesis": latest, "sortedcontainers": sortedcontainers.version}
    changed = {name: new for name, new in selected.items() if new != old[name]}
    if not changed:
        return {}
    if any(osv("PyPI", list(selected.items())).values()):
        raise ValueError("the selected Hypothesis closure has a known advisory")
    metadata = _object(get_json(_pypi("hypothesis", latest)).get("info"))
    requirements = _list(metadata.get("requires_dist") or [])
    mandatory = [value for value in requirements if not re.search(r"\bextra\s*==", _string(value))]
    if len(mandatory) != 1 or not re.match(r"sortedcontainers(?:\b|\[)", _string(mandatory[0])):
        raise ValueError("Hypothesis's runtime dependency closure has changed")
    terms = _object(_literal(path, "EXPECTED_LICENSE_SHA256"))
    licenses: dict[str, tuple[str, str]] = {}
    for name, value in terms.items():
        if not isinstance(value, tuple) or len(value) != 2:
            raise ValueError("campaign license declaration has changed shape")
        licenses[name] = _string(value[0]), _string(value[1])
    hypothesis_license, native = _generator_native(wheels, licenses["hypothesis"][1])
    licenses["hypothesis"] = hypothesis_license, licenses["hypothesis"][1]
    if "sortedcontainers" in changed:
        raw = _wheel_bytes("sortedcontainers", sortedcontainers, 4_000_000)
        with zipfile.ZipFile(io.BytesIO(raw)) as wheel:
            license_path = licenses["sortedcontainers"][0].replace(old["sortedcontainers"], sortedcontainers.version)
            if (not _zip_member(wheel, license_path)
                    or sha256_bytes(wheel.read(license_path)) != licenses["sortedcontainers"][1]):
                raise ValueError("the sortedcontainers wheel has changed license text")
        licenses["sortedcontainers"] = license_path, licenses["sortedcontainers"][1]
    previous = path.read_bytes()
    source = _generator_source(previous.decode("utf-8"), old, selected, cutoff, licenses, native)
    inventory = root / wheel_pins.INVENTORY
    previous_wheels = inventory.read_bytes()
    updated = _updated_wheels(root, changed, {
        "hypothesis": {wheel.filename: wheel.digest for wheel in wheels},
        "sortedcontainers": {sortedcontainers.filename: sortedcontainers.digest},
    })
    changes = {name: (old[name], version) for name, version in changed.items()}
    notices = _notice_updates((root / NOTICES).read_text(encoding="utf-8"), changes)
    path.write_text(source, encoding="utf-8", newline="\n")
    qualified = False
    try:
        inventory.write_bytes(updated)
        report = _object(json.loads(_replay(root, ["generated-tests"])))
        if report.get("status") != "qualified-isolated":
            raise ValueError("the Hypothesis campaign replay did not qualify")
        (root / NOTICES).write_text(notices, encoding="utf-8", newline="\n")
        qualified = True
    finally:
        if not qualified:
            path.write_bytes(previous)
            inventory.write_bytes(previous_wheels)
    return changed


def review(root: Path, *, apply: bool, keep: frozenset[str] = frozenset()) -> list[Finding]:
    """Audit the locked and isolated Python dependencies and resolve upgrades when selected."""
    locked = _locked(root)
    optional = _qualification_pins(root)
    project = (root / PROJECT).read_text(encoding="utf-8")
    if unsupported := keep - _declared(project).keys() - {"uv"}:
        raise ValueError(f"only direct Python and uv pins can be held: {', '.join(sorted(unsupported))}")
    uv_pin = _uv_pin(project)
    versions = {**optional, **locked, "uv": uv_pin}
    with ThreadPoolExecutor(max_workers=6) as requests:
        compare = dict(zip(versions, requests.map(_latest, versions), strict=True))

    pip = _pip()
    findings = [*_runtime(root), pip, _sarif_schema_review(root)]
    try:
        findings.append(_verify_wheels(root, {"uv": uv_pin, **_generator_pins(root)}))
    except (OSError, ValueError, KeyError) as error:
        findings.append(Finding("python", "bootstrap and generator wheels", "", "", "error",
                                wheel_pins.INVENTORY.as_posix(), str(error)))
        apply = False
    external = {**optional, "uv": uv_pin}
    if pip.current:
        external["pip"] = pip.current
    findings.extend(_external_advisories(external))
    audited: list[Finding] = []
    changes: dict[str, tuple[str, str]] = {}
    sarif_applied: dict[str, str] = {}
    generator_applied: dict[str, str] = {}
    uv = shutil.which("uv")
    if uv is None:
        findings.append(Finding("python", "locked Python advisory scan", "", "", "error", OSV,
                                f"uv {uv_pin} is required to audit the locked Python graph"))
    else:
        try:
            audited = _check_lock(uv, root)
            if apply and any(not error and _status(versions[name], latest) == "outdated"
                             for name, (latest, error) in compare.items() if name not in optional and name not in keep):
                changes, extra = _upgrade(root, uv, project, locked, compare["uv"][0], audited, keep=keep)
                findings.extend(extra)
        except (OSError, ValueError, subprocess.SubprocessError) as error:
            findings.append(Finding("python", "locked Python advisory scan", "", "", "error", OSV, str(error)))
    sarif = _sarif_pins(root)
    if apply and any(not compare[name][1] and _status(wheel.version, compare[name][0]) == "outdated"
                     for name, wheel in sarif.items()):
        try:
            sarif_applied = _upgrade_sarif(root, sarif)
        except (OSError, ValueError, zipfile.BadZipFile, KeyError, subprocess.SubprocessError) as error:
            findings.append(Finding("python", "SARIF reader upgrade", "", "", "manual", PYPI, str(error)))
    generator = _generator_pins(root)
    if apply and any(not compare[name][1] and _status(version, compare[name][0]) == "outdated"
                     for name, version in generator.items()):
        try:
            generator_applied = _upgrade_generator(root, generator)
        except (OSError, ValueError, zipfile.BadZipFile, KeyError, subprocess.SubprocessError) as error:
            findings.append(Finding("python", "Hypothesis campaign upgrade", "", "", "manual", PYPI, str(error)))
    findings.extend(audited)
    for name, version in sorted(versions.items()):
        latest, error = compare[name]
        source = f"{PYPI}/project/{name}/"
        detail = "Frozen qualification wheel requires hash, license and replay review." if name in optional else ""
        status = "error" if error else _status(version, latest, manual=name in optional)
        selected = ""
        if name in changes:
            selected = changes[name][1]
            status, detail = "applied", f"Selected {selected} under the lock and wheel policy."
        elif name in sarif_applied:
            selected = sarif_applied[name].split()[0]
            status, detail = "applied", f"Selected {sarif_applied[name]} and passed the independent SARIF replay."
        elif name in generator_applied:
            selected = generator_applied[name]
            status, detail = "applied", f"Selected {selected} and passed the full isolated campaign."
        elif apply and name in keep and status == "outdated":
            status, detail = "manual", "Kept the exact pin after candidate validation failed with the newer version."
        elif apply and status == "outdated":
            detail = "The current cooldown, solver, or qualification checks held this pin."
        findings.append(Finding("python", name, version, latest, status, source, error or detail, selected))
    return findings
