# SPDX-License-Identifier: Apache-2.0
"""Audit all repository dependency classes and apply validated upgrades on request."""

import argparse
import concurrent.futures
import json
import os
import re
import subprocess
import sys
import tempfile
import tomllib
from collections.abc import Callable, Generator
from contextlib import contextmanager
from dataclasses import asdict, replace
from datetime import UTC, datetime
from pathlib import Path
from typing import cast

from toolchain import (
    corpus,
    dependency_browser,
    dependency_ci,
    dependency_native,
    dependency_python,
    packages,
    playground_browser,
)
from toolchain.atomic import publish_report
from toolchain.dependency_audit import Finding
from toolchain.env import freehold_target_path

type Reviewer = Callable[[Path, bool], list[Finding]]

_FAILURES = (OSError, ValueError, KeyError, TypeError, RuntimeError, subprocess.SubprocessError)
_SECTIONS = ("python", "ci", "browser", "native", "inventory")
_MANIFEST = re.compile(
    r"(?:[^/]+\.opam|[^/]+\.lock|[^/]+\.lockb|(?:requirements|constraints)[^/]*\.txt|"
    r"(?:pyproject|Cargo|holdfast-package|holdfast-workspace|Pipfile)\.toml|Pipfile|package(?:-lock)?\.json|"
    r"pnpm-lock\.yaml|go\.(?:mod|sum)|Gemfile|Dockerfile(?:\.[^/]+)?|pom\.xml|"
    r"build\.gradle(?:\.kts)?|CMakeLists\.txt|vcpkg\.json|conanfile\.(?:txt|py)|\.gitmodules)\Z")
_OWNED_MANIFESTS = frozenset({"tools/pyproject.toml", "tools/uv.lock", packages.WORKSPACE_MANIFEST})
_PACKET_CARGO = "tools/rust/packet"
_PACKET_FILES = frozenset(f"{_PACKET_CARGO}/{name}" for name in (
    "Cargo.toml", "Cargo.lock", "client/Cargo.toml", "validator/Cargo.toml"))
_TEXTMATE_MANIFEST = "tools/editor/textmate/package.json"
_NPM_DEPENDENCIES = ("dependencies", "devDependencies", "peerDependencies", "optionalDependencies",
                     "bundledDependencies", "bundleDependencies")
_CHECKER_FAILURE = re.compile(rb"^FAIL (ty|ruff|rumdl|zizmor)(?:-config)?:", re.MULTILINE)
_OPAM_WORKSPACE = "opam-qualification"


def _git(root: Path, *args: str, data: bytes | None = None) -> bytes:
    result = subprocess.run(["git", *args], cwd=root, input=data, capture_output=True,
                            stdin=subprocess.DEVNULL if data is None else None,
                            env=corpus.git_environment(root), timeout=120, check=False)
    if result.returncode:
        message = result.stderr.decode("utf-8", errors="replace").strip()
        raise ValueError(f"git {args[0]} failed: {message}")
    return result.stdout


def _names(data: bytes) -> list[str]:
    return [part.decode("utf-8") for part in data.split(b"\0") if part]


def _workspace_packages(root: Path, paths: list[str], *, configured: bool = False) -> list[Finding]:
    roots: set[Path] = set()
    if configured:
        workspace = root.resolve(strict=True)
        manifest = packages._path(workspace, packages.WORKSPACE_MANIFEST)
        raw = packages._read(manifest, packages.MAX_SOURCE_BYTES)
        roots = {path.relative_to(workspace) for path in packages.workspace_roots(workspace, raw)}
    owners: dict[str, Path] = {}
    manifests = [(path, tomllib.loads((root / path).read_text(encoding="utf-8"))) for path in paths]
    revisions: set[tuple[Path, str, str]] = set()
    for path, doc in manifests:
        directory = Path(path).parent
        if directory.name != doc["revision"] or directory.parent.name != doc["name"]:
            raise ValueError(f"{path} must be under its declared package name and revision.")
        folder = directory.parent.parent
        if folder in roots and owners.setdefault(doc["name"], folder) != folder:
            raise ValueError(f"Ambiguous workspace package: {doc['name']}")
        revisions.add((folder, doc["name"], doc["revision"]))
    findings = []
    for path, doc in manifests:
        for name, pin in doc.get("dependencies", {}).items():
            folder = Path(path).parents[2]
            provider = owners.get(name) if folder in roots else folder
            if provider is not None and (provider, name, pin) in revisions:
                status, detail = "current", "Repository-local package revision."
            elif (path, name, pin) == ("examples/interface-packages/review/v1/holdfast-package.toml", "freehold", "v1"):
                status, detail = "manual", "Supply the external FreeHold interface export before locking the review client."
            else:
                status, detail = "error", "Local revision is missing from this workspace."
            findings.append(Finding("inventory", name, pin, "", status, path, detail))
    return findings


def _packet_cargo(root: Path) -> Finding:
    """Require the [packet workspace](../../rust/packet/Cargo.toml) to remain entirely local."""
    def read(name: str) -> dict[str, object]:
        return cast("dict[str, object]", tomllib.loads((root / _PACKET_CARGO / name).read_text(encoding="utf-8")))

    workspace = read("Cargo.toml")
    validator = read("validator/Cargo.toml")
    client = read("client/Cargo.toml")
    packages = []
    for manifest, name in ((validator, "holdfast-packet"), (client, "packet-client")):
        package = manifest.get("package")
        if not isinstance(package, dict) or package.get("name") != name or not isinstance(package.get("version"), str):
            raise ValueError(f"Expected local package {name} in {_PACKET_CARGO}.")
        packages.append({"name": name, "version": package["version"]})
    expected_lock = {"version": 4, "package": [packages[0], dict(packages[1], dependencies=["holdfast-packet"])]}
    local = (workspace.keys() <= {"workspace", "profile"}
             and workspace.get("workspace") == {"members": ["validator", "client"], "resolver": "3"}
             and validator.keys() == {"package"} and client.keys() == {"package", "dependencies"}
             and client["dependencies"] == {"holdfast-packet": {"path": "../validator"}}
             and read("Cargo.lock") == expected_lock)
    return Finding("inventory", "packet Cargo workspace", "", "", "current" if local else "error", _PACKET_CARGO,
                   "Only the local validator and client." if local else "Review changed Cargo dependencies and lock.")


def _inventory(root: Path, _apply: bool) -> list[Finding]:
    paths = _names(_git(root, "ls-files", "-z"))
    manifests = [path for path in paths if _MANIFEST.fullmatch(Path(path).name)]
    holdfast = [path for path in manifests if Path(path).name == "holdfast-package.toml"]
    results = _workspace_packages(root, holdfast, configured=packages.WORKSPACE_MANIFEST in manifests)
    if _PACKET_FILES.intersection(manifests):
        if not _PACKET_FILES.issubset(manifests):
            raise ValueError("Incomplete packet Cargo workspace inventory.")
        results.append(_packet_cargo(root))
    for path in manifests:
        if path in _PACKET_FILES:
            continue
        if path == _TEXTMATE_MANIFEST:
            manifest: object = json.loads((root / path).read_text(encoding="utf-8"))
            if not isinstance(manifest, dict):
                raise ValueError(f"{path} does not contain a package manifest")
            if any(manifest.get(field) for field in _NPM_DEPENDENCIES):
                results.append(Finding("inventory", "TextMate extension npm dependencies", "", "", "error", path,
                                       "Add these package dependencies to the browser audit before using them."))
            continue
        if path not in _OWNED_MANIFESTS and path not in holdfast and not re.fullmatch(r"tools/opam/[^/]+\.lock", path):
            results.append(Finding("inventory", "dependency manifest", "", "", "error", path,
                                   "This tracked manifest needs a dependency audit provider."))
    return results


def _reviewers(origin: Path, browser: Path | None) -> dict[str, Reviewer]:
    common = Path(os.fsdecode(_git(origin, "rev-parse", "--path-format=absolute", "--git-common-dir").rstrip(b"\r\n"))).parent
    syntax_inputs = tuple(checkout / "out/highlight-consumers" for checkout in dict.fromkeys((origin, common)))
    native_origin = origin if (origin / "out/highlight-consumers").is_dir() else common
    return {
        "python": lambda root, apply: dependency_python.review(root, apply=apply),
        "ci": lambda root, apply: dependency_ci.review(root, apply=apply),
        "browser": lambda root, apply: dependency_browser.review(root, apply=apply, browser=browser, inputs=syntax_inputs),
        "native": lambda root, apply: dependency_native.review(
            root, apply=apply, origin=native_origin, opam_workspace=root.parent / _OPAM_WORKSPACE),
        "inventory": _inventory,
    }


def _failure(section: str, error: BaseException) -> Finding:
    return Finding(section, "audit coverage", "", "", "error", "", str(error))


def _audit(root: Path, reviewers: dict[str, Reviewer]) -> list[Finding]:
    findings = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=len(reviewers)) as pool:
        tasks = {pool.submit(review, root, False): section for section, review in reviewers.items()}
        for task in concurrent.futures.as_completed(tasks):
            try:
                findings.extend(task.result())
            except _FAILURES as error:
                findings.append(_failure(tasks[task], error))
    return findings


def _patch(root: Path) -> bytes:
    return _git(root, "diff", "--binary", "--no-ext-diff", "HEAD", "--")


def _restore(root: Path, patch: bytes) -> None:
    _git(root, "restore", "--source=HEAD", "--staged", "--worktree", "--", ".")
    if patch:
        _git(root, "apply", "--binary", "-", data=patch)


def _stage(root: Path, section: str, review: Reviewer, *,
           keep: frozenset[str] = frozenset()) -> tuple[list[Finding], bool]:
    before = _patch(root)
    try:
        findings = dependency_python.review(root, apply=True, keep=keep) if keep else review(root, True)
    except _FAILURES as error:
        _restore(root, before)
        return [_failure(section, error)], False
    if _git(root, "ls-files", "--others", "--exclude-standard", "-z"):
        raise ValueError(f"{section} left an untracked candidate file")
    return findings, before != _patch(root)


@contextmanager
def _validation_checkout(root: Path) -> Generator[Path]:
    """Give source-closure checks a matching HEAD without changing the upgrade diff."""
    revision = _git(root, "-c", "user.name=HoldFast dependency audit", "-c", "user.email=audit@example.invalid",
                    "stash", "create").decode().strip()
    checkout = root.parent / "verify"
    _git(root, "worktree", "add", "--detach", "--quiet", str(checkout), revision)
    try:
        yield checkout
    finally:
        _git(root, "worktree", "remove", "--force", str(checkout))


def _validate(root: Path, log: Path) -> bool:
    python = Path(sys.executable)
    uv = dependency_python.validation_uv(root)
    opam_workspace = root.parent / _OPAM_WORKSPACE
    env = (
        dependency_native.opam_environment(opam_workspace)
        if opam_workspace.is_dir() and _git(root, "diff", "--name-only", "-z", "HEAD", "--", "tools/opam")
        else os.environ.copy()
    )
    if uv is not None:
        env["PATH"] = os.pathsep.join((str(uv.parent), env.get("PATH", "")))
    env.pop("VIRTUAL_ENV", None)
    env.pop("UV_PROJECT_ENVIRONMENT", None)
    # The detached candidate may live outside the directory containing FreeHold.
    if not env.get("HOLDFAST_TARGET", "") and not env.get("VOS_MODEL", ""):
        target = freehold_target_path()
        if target is not None:
            env["HOLDFAST_TARGET"] = str(target)
    workflows = bool(_git(root, "diff", "--name-only", "-z", "HEAD", "--", ".github"))
    manifest = _git(root, "diff", "--no-ext-diff", "--unified=0", "HEAD", "--", "tools/pyproject.toml")
    workflows |= bool(re.search(rb'^[-+].*"zizmor==', manifest, re.MULTILINE))
    with _validation_checkout(root) as checkout, log.open("ab") as stream:
        stream.write(b"\n== HoldFast candidate validation\n")
        stream.flush()
        try:
            result = subprocess.run([str(python), "tools/run.py", "validate"], cwd=checkout, env=env,
                                    stdin=subprocess.DEVNULL, stdout=stream, stderr=subprocess.STDOUT,
                                    timeout=3_000, check=False)
            if result.returncode != 0:
                return False
            if workflows:
                tool = ["wsl", "-u", "root", "-e", "uv"] if sys.platform == "win32" else [str(uv) if uv else "uv"]
                result = subprocess.run([*tool, "run", "--isolated", "--project", "tools", "--locked", "--only-group",
                                         "workflows", "zizmor", "--offline", "--strict-collection", ".github"],
                                        cwd=checkout, env=env, stdin=subprocess.DEVNULL, stdout=stream,
                                        stderr=subprocess.STDOUT, timeout=300, check=False)
                if result.returncode:
                    stream.write(b"\nFAIL zizmor: workflow validation did not pass\n")
                return result.returncode == 0
        except (OSError, subprocess.TimeoutExpired) as error:
            stream.write(f"{error}\n".encode())
            return False
    return True


def _rejected(findings: list[Finding], log: Path) -> list[Finding]:
    return [replace(item, status="manual", selected="",
                    detail=f"{item.detail} Candidate validation failed. See {log}.".strip())
            if item.status == "applied" else item for item in findings]


def _retry(root: Path, section: str, review: Reviewer, log: Path) -> list[Finding]:
    before = _patch(root)
    keep = frozenset[str]()
    while True:
        results, modified = _stage(root, section, review, keep=keep)
        start = log.stat().st_size
        if not modified or _validate(root, log):
            return results
        _restore(root, before)
        with log.open("rb") as stream:
            stream.seek(start)
            markers = _CHECKER_FAILURE.findall(stream.read())
        failed = frozenset(name for name in ("ty", "ruff", "rumdl", "zizmor") if name.encode("ascii") in markers)
        if section != "python" or failed <= keep:
            return [*_rejected(results, log), Finding(section, "candidate validation", "", "", "error",
                                                       str(log), "The candidate was rolled back.")]
        keep |= failed
        print(f"Retrying Python with held checker pins: {', '.join(sorted(keep))}", file=sys.stderr, flush=True)


def _candidates(root: Path, reviewers: dict[str, Reviewer], log: Path) -> list[Finding]:
    results: dict[str, list[Finding]] = {}
    changed = []
    for section, review in reviewers.items():
        print(f"Checking {section} dependencies", file=sys.stderr, flush=True)
        results[section], modified = _stage(root, section, review)
        if modified:
            changed.append(section)
    if changed and not _validate(root, log):
        _restore(root, b"")
        for section in changed:
            results[section] = _retry(root, section, reviewers[section], log)
    return [item for group in results.values() for item in group]


def _upgrade(root: Path, reviewers: dict[str, Reviewer]) -> list[Finding]:
    baseline = _git(root, "rev-parse", "HEAD").decode().strip()
    if _git(root, "status", "--porcelain", "-z"):
        raise ValueError("dependency upgrades require a clean repository worktree")
    output = (root / "out" / "dependency-audit").resolve()
    if not output.is_relative_to(root):
        raise ValueError("the dependency audit workspace resolves outside the checkout")
    output.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=output, prefix="validate-", suffix=".log", delete=False) as stream:
        log = Path(stream.name)
    # Keep the validation interpreter outside the system temporary directory for provenance checks.
    workspace = Path.home() if sys.platform == "linux" and "native" in reviewers else output
    with tempfile.TemporaryDirectory(prefix="stage-", dir=workspace) as target:
        stage = Path(target).resolve() / "checkout"
        _git(root, "worktree", "add", "--detach", "--quiet", str(stage), baseline)
        try:
            findings = _candidates(stage, reviewers, log)
            patch = _patch(stage)
        finally:
            _git(root, "worktree", "remove", "--force", str(stage))
    if patch:
        if (_git(root, "rev-parse", "HEAD").decode().strip() != baseline
                or _git(root, "status", "--porcelain", "-z")):
            raise ValueError("the destination worktree changed during dependency validation")
        _git(root, "apply", "--check", "--binary", "-", data=patch)
        _git(root, "apply", "--binary", "-", data=patch)
    return findings


def _report_path(root: Path, destination: Path) -> Path:
    resolved = destination.resolve()
    if resolved.is_relative_to(root):
        relative = resolved.relative_to(root)
        if ".git" in relative.parts or relative.as_posix() in _names(_git(root, "ls-files", "-z")):
            raise ValueError("dependency report must be outside tracked files and Git metadata")
    return resolved


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="run.py dependencies", description=__doc__, suggest_on_error=True)
    parser.add_argument("--apply", action="store_true", help="apply upgrades that pass staged validation")
    parser.add_argument("--only", choices=_SECTIONS, action="append", help="select a class for targeted work")
    parser.add_argument("--report", type=Path, help="write a structured JSON report")
    parser.add_argument("--browser", type=Path, help="select Chromium or Edge for browser upgrade qualification")
    args = parser.parse_args(argv)
    try:
        root = corpus.find_root()
        destination = _report_path(root, args.report) if args.report is not None else None
        revision = _git(root, "rev-parse", "HEAD").decode().strip()
        browser = args.browser.resolve() if args.browser is not None else playground_browser.installed_browser()
        available = _reviewers(root, browser)
        selected = {name: review for name, review in available.items() if not args.only or name in args.only}
        findings = _upgrade(root, selected) if args.apply else _audit(root, selected)
        findings = [replace(item, selected=item.selected or item.latest or item.current)
                    if item.status == "applied" else item for item in findings]
        findings.sort(key=lambda item: (item.category, item.name, item.current, item.status, item.source, item.detail))
        for item in findings:
            versions = f" {item.current}" if item.current else ""
            target = item.selected or item.latest
            if target and target != item.current:
                versions += f" -> {target}"
            print(f"{item.status:8} {item.category}/{item.name}{versions}")
            for value in (item.detail, item.source):
                if value:
                    print(f"         {value}")
        if destination is not None:
            destination.parent.mkdir(parents=True, exist_ok=True)
            publish_report(destination, {"schema": 1, "revision": revision, "created_at": datetime.now(UTC).isoformat(),
                                         "apply": args.apply, "sections": list(selected),
                                         "findings": [asdict(item) for item in findings]})
        return int(any(item.status in {"error", "security"} for item in findings))
    except _FAILURES as error:
        print(f"Dependency audit failed: {error}", file=sys.stderr)
        return 1
