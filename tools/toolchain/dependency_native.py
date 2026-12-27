# SPDX-License-Identifier: Apache-2.0
"""Audit native toolchains, external qualification readers, and platform packages."""

import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import tomllib
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
from dataclasses import replace
from io import BytesIO
from pathlib import Path
from typing import cast
from urllib.parse import urlencode

from toolchain import corpus, dependency_browser, dependency_python, node_runtime
from toolchain.dependency_audit import (
    OSV,
    Finding,
    get_bytes,
    get_json,
    github_refs,
    github_release,
    osv,
)
from toolchain.hashing import sha256_bytes

OPAM = "https://opam.ocaml.org"
NODE = "https://nodejs.org/dist"
LAUNCHPAD = "https://api.launchpad.net/1.0/ubuntu"
NOTICE = Path("THIRD-PARTY.md")
PROOFENV = Path("tools/toolchain/proofenv.py")
MENHIR_FORK = Path("tools/toolchain/menhir_fork.py")
ANTE_COMPARE = Path("tools/toolchain/ante_borrow_compare.py")
COPY_TRIAL = Path("tools/toolchain/cli/holdfast_copy_trial.py")
NODE_RUNTIME = Path("tools/toolchain/node_runtime.py")
JAVASCRIPT = Path("tools/toolchain/javascript.py")
TRACE_VIEWER = Path("tools/toolchain/trace_viewer.py")
OXC = "oxc-project/oxc"
PERFETTO = "google/perfetto"
PERFETTO_FILES = "https://commondatastorage.googleapis.com/perfetto-luci-artifacts"
ANTE = "jfecher/ante"
FREEHOLD = "symbiogenesis/FreeHold"
NATIVE_TOOLS = ("opam", "cc", "make", "pkg-config", "readelf")
_OCAML_COMPILER = "ocaml-base-compiler"
_OPAM_UPGRADE = {_OCAML_COMPILER, "dune"}
_OCAML_VERSIONED = {"ocaml", "ocaml-compiler"}
_COMPILER_METADATA = {"compiler-cloning": "enabled"}
_VERSION = r"[0-9]+(?:\.[0-9]+)*"
_HASH = r"[a-f0-9]{40}"
_BYTE_PIN = "The upstream bytes, distribution terms, and target qualification need review."
_SNAPSHOT = "This is a frozen comparison or protocol snapshot. Requalify a replacement against the same observations."


def _read(root: Path, path: str | Path) -> str:
    return (root / path).read_text(encoding="utf-8")


def _text(url: str) -> str:
    return get_bytes(url).decode("utf-8")


def _pin(text: str, pattern: str) -> str:
    match = re.search(pattern, text, re.MULTILINE)
    if match is None:
        raise ValueError(f"missing expected dependency identity matching {pattern}")
    value = match.group(1)
    if value is None:
        raise ValueError(f"empty dependency identity matching {pattern}")
    return cast("str", value)


def _constant(root: Path, filename: str | Path, name: str) -> str:
    return _pin(_read(root, filename), rf'^{name} = "([^"\n]+)"$')


def _version_key(version: str) -> tuple[int, ...]:
    return tuple(map(int, re.findall(r"\d+", version)))


def _list_response(url: str) -> list[dict[str, object]]:
    result: object = json.loads(get_bytes(url))
    if not isinstance(result, list) or any(not isinstance(item, dict) for item in result):
        raise ValueError(f"{url} did not return a list of objects")
    return cast("list[dict[str, object]]", result)


def _latest_release(repo: str) -> tuple[str, str]:
    tag, link = github_release(repo)
    return _pin(tag, rf"({_VERSION})(?:-binary)?$"), link


def _oxlint_release() -> tuple[str, str]:
    releases = _list_response(f"https://api.github.com/repos/{OXC}/releases?per_page=30")
    versions = [tag.removeprefix("oxlint_v") for release in releases
                if release.get("draft") is False and release.get("prerelease") is False
                and isinstance(tag := release.get("tag_name"), str)
                and re.fullmatch(r"oxlint_v[0-9]+\.[0-9]+\.[0-9]+", tag)]
    version = max(versions, key=_version_key, default="")
    return version, f"https://github.com/{OXC}/releases/tag/oxlint_v{version}"


def _oxlint_finding(root: Path) -> Finding:
    return _observe("qualification", "Oxlint", _constant(root, JAVASCRIPT, "VERSION"),
                    f"https://github.com/{OXC}/releases", _oxlint_release, _BYTE_PIN, snapshot=True)


def _latest_opam(url: str, *, fixed: str | None = None) -> str:
    headings = re.findall(r"<h2>(.*?)</h2>", _text(url), re.DOTALL)
    versions = next((heading for heading in headings if 'class="package-version"' in heading), "")
    if fixed is not None:
        if f'<span class="package-version">{fixed}</span>' not in versions:
            raise ValueError(f"virtual package version {fixed} is missing from {url}")
        return fixed
    choices = re.findall(rf'<span class="package-version">({_VERSION}|base)</span>', versions)
    if not choices:
        raise ValueError(f"no stable package version reported by {url}")
    return max(choices, key=_version_key)


def _section(lock: str, field: str) -> dict[str, str]:
    quoted = _pin(lock, rf"^{field}: \[([^]]+)\]")
    atoms = re.findall(r'"([A-Za-z0-9_-]+)\.([A-Za-z0-9_.+~-]+)"', quoted)
    if len(atoms) != quoted.count('"') // 2 or not atoms or len(dict(atoms)) != len(atoms):
        raise ValueError(f"malformed or duplicate opam {field} package identities")
    return dict(atoms)


def _observe(category: str, name: str, current: str, source: str,
             query: Callable[[], str | tuple[str, str]], detail: str = "", *, snapshot: bool = False) -> Finding:
    try:
        observed = query()
    except (OSError, ValueError) as error:
        return Finding(category, name, current, "", "error", source, str(error))
    latest, link = (observed, source) if isinstance(observed, str) else observed
    if not latest:
        return Finding(category, name, current, "", "error", source, "Upstream returned an empty version.")
    if current.removeprefix("v") == latest.removeprefix("v"):
        return Finding(category, name, current, latest, "current", link)
    if snapshot:
        return Finding(category, name, current, latest, "manual", link, detail)
    status = "outdated" if _version_key(latest) > _version_key(current) else "manual"
    return Finding(category, name, current, latest, status, link, detail or (
        "Selected version is newer than the reported stable release." if status == "manual" else ""))


def _opam_findings(locks: dict[Path, str]) -> list[Finding]:
    switches: dict[tuple[str, str], list[str]] = {}
    for path, lock in locks.items():
        for package in _section(lock, "installed").items():
            switches.setdefault(package, []).append(path.stem)
    pairs = sorted(switches)

    def observe(pair: tuple[str, str]) -> Finding:
        name, version = pair
        # The virtual packages follow the base compiler in their own switch.
        registry_name = _OCAML_COMPILER if name in _OCAML_VERSIONED else name
        url = f"{OPAM}/packages/{registry_name}/"
        detail = ""
        if name.startswith("rocq-"):
            detail = "Refresh the proof kernel advisory register and replay qualification."
        elif name not in _OPAM_UPGRADE | _OCAML_VERSIONED:
            detail = "Verify the updated package's upstream terms and its effect on the qualified opam closure."
        finding = _observe("opam", name, version, url, lambda: _latest_opam(url, fixed=_COMPILER_METADATA.get(name)),
                           detail)
        status = "manual" if detail and finding.status == "outdated" else finding.status
        installed = f"Locked in {', '.join(switches[pair])}."
        return replace(finding, status=status, detail=f"{installed} {finding.detail}".strip())

    with ThreadPoolExecutor(max_workers=6) as executor:
        findings = list(executor.map(observe, pairs))
    try:
        matches = osv("opam", pairs)
    except ValueError as error:
        findings.append(Finding("opam", "OSV advisories", "", "", "error", OSV, str(error)))
    else:
        for (name, version), identifiers in matches.items():
            findings.extend(Finding("opam", name, version, "", "security", f"https://osv.dev/vulnerability/{identifier}",
                                    f"{identifier} affects {', '.join(switches[name, version])}.")
                            for identifier in identifiers)
        findings.append(Finding("opam", "OSV advisories", str(len(matches)), "", "current", OSV,
                                f"Checked {len(matches)} exact package versions."))
    return findings


def _node_version(major: str | None) -> str:
    versions = _list_response(f"{NODE}/index.json")
    candidates = [value for item in versions if isinstance(value := item.get("version"), str)
                  and re.fullmatch(r"v\d+\.\d+\.\d+", value)
                  and ((major is None and bool(item.get("lts"))) or value.split(".")[0] == major)]
    return max(candidates, key=_version_key, default="")


def _node_security(current: str) -> list[Finding]:
    url = f"{NODE}/index.json"
    try:
        versions = _list_response(url)
    except (OSError, ValueError) as error:
        return [Finding("qualification", "Node.js security releases", current, "", "error", url, str(error))]
    fixes = sorted((value for item in versions if item.get("security") is True
                    and isinstance(value := item.get("version"), str)
                    and value.partition(".")[0] == current.partition(".")[0]
                    and re.fullmatch(r"v\d+\.\d+\.\d+", value) and _version_key(value) > _version_key(current)),
                   key=_version_key)
    detail = f"Newer same-major security releases: {', '.join(fixes)}" if fixes else "Checked the upstream security release flags."
    return [Finding("qualification", "Node.js security releases", current, fixes[-1] if fixes else current,
                    "security" if fixes else "current", url, detail)]


def _ubuntu_version(series: str, source: str) -> str:
    query = urlencode({"ws.op": "getPublishedSources", "source_name": source, "exact_match": "true",
                       "distro_series": f"{LAUNCHPAD}/{series}", "status": "Published"})
    response = get_json(f"{LAUNCHPAD}/+archive/primary?{query}")
    entries = response.get("entries")
    if not isinstance(entries, list):
        return ""
    versions = [version for entry in entries if isinstance(entry, dict)
                and entry.get("pocket") in {"Release", "Updates", "Security"}
                and isinstance(version := entry.get("source_package_version"), str)]
    return max(versions, key=_version_key, default="")


def _swift_version() -> str:
    url = "https://www.swift.org/api/v1/install/releases.json"
    versions: list[str] = []
    for item in _list_response(url):
        name, targets = item.get("name"), item.get("platforms")
        if (isinstance(name, str) and re.fullmatch(_VERSION, name) and isinstance(targets, list)
                and any(isinstance(target, dict) and target.get("platform") in {"Linux", "Windows"}
                        for target in targets)):
            versions.append(name)
    return max(versions, key=_version_key, default="")


def _git_revision(repo: str, ref: str = "HEAD") -> str:
    remote_ref = ref if ref == "HEAD" else f"refs/tags/{ref}"
    records = github_refs(repo)
    digest = records.get(f"{remote_ref}^{{}}", records.get(remote_ref, ""))
    if re.fullmatch(_HASH, digest) is None:
        raise ValueError(f"no commit returned for {repo} {ref}")
    return digest


def _emacs_version() -> str:
    url = "https://ftp.gnu.org/gnu/emacs/"
    return max(re.findall(r'href="emacs-([.\d]+)\.tar\.xz"', _text(url)), key=_version_key, default="")


def _emacs_library(version: str, path: str) -> str:
    source = f"https://raw.githubusercontent.com/emacs-mirror/emacs/emacs-{version}/lisp/{path}.el"
    return _pin(_text(source), r"^;+\s*Version:\s*([\d.]+)")


def _jsonrpc(current_emacs: str) -> Finding:
    url = "https://github.com/emacs-mirror/emacs"
    try:
        current = _emacs_library(current_emacs, "jsonrpc")
    except (OSError, ValueError) as error:
        return Finding("qualification", "Emacs JSONRPC", f"bundled with Emacs {current_emacs}", "", "error", url, str(error))
    return _observe("qualification", "Emacs JSONRPC", current, url,
                    lambda: _emacs_library(_emacs_version(), "jsonrpc"), _BYTE_PIN)


def _cargo_registry_pairs(lock: str) -> list[tuple[str, str]]:
    packages = tomllib.loads(lock).get("package")
    if not isinstance(packages, list):
        raise TypeError("Ante Cargo.lock has no package entries")
    pairs: set[tuple[str, str]] = set()
    for package in packages:
        if not isinstance(package, dict):
            raise TypeError("Ante Cargo.lock has a malformed package entry")
        registry = package.get("source")
        name = package.get("name")
        version = package.get("version")
        if not isinstance(name, str) or not isinstance(version, str):
            raise TypeError("Ante Cargo.lock package has no exact identity")
        if registry is None:
            continue
        if registry != "registry+https://github.com/rust-lang/crates.io-index":
            raise ValueError(f"Ante Cargo.lock package {name} has an unsupported source: {registry}")
        pairs.add((name, version))
    if not pairs:
        raise ValueError("Ante Cargo.lock has no registry dependencies")
    return sorted(pairs)


def _ante_cargo_findings(root: Path) -> list[Finding]:
    revision = _constant(root, ANTE_COMPARE, "ANTEREV")
    source = f"https://raw.githubusercontent.com/{ANTE}/{revision}/Cargo.lock"
    try:
        matches = osv("crates.io", _cargo_registry_pairs(_text(source)))
    except (OSError, TypeError, ValueError) as error:
        return [Finding("comparison", "Ante Cargo.lock", revision, "", "error", source, str(error))]
    findings = [Finding("comparison", "Ante Cargo.lock", revision, "", "current", source,
                        f"Checked {len(matches)} exact crates.io package versions across the lock.")]
    findings.extend(
        Finding("comparison", f"Ante crate {name}", version, "", "security",
                f"https://osv.dev/vulnerability/{identifier}",
                f"{identifier} affects the frozen Ante lock. Review a replacement with the comparison.")
        for (name, version), identifiers in matches.items() for identifier in identifiers
    )
    return findings


def _copy_service_finding(root: Path) -> Finding:
    revision = _constant(root, COPY_TRIAL, "BASELINE")
    digest = _constant(root, COPY_TRIAL, "CONFIG_SHA256")
    source = f"https://github.com/{FREEHOLD}/blob/{revision}/copy-service/README.md#standalone-source-preparation"
    detail = f"{_SNAPSHOT} Prepared configuration SHA-256: {digest}."
    finding = _observe("snapshot", "FreeHold copy-service", revision, source,
                       lambda: _git_revision(FREEHOLD), detail, snapshot=True)
    return replace(finding, detail=detail) if finding.status == "current" else finding


def _menhir_finding(root: Path) -> Finding:
    revision = _constant(root, MENHIR_FORK, "SOURCE_REVISION")
    remote = _constant(root, MENHIR_FORK, "SOURCE_URL")

    def head() -> str:
        try:
            environment = corpus.git_environment(root) or os.environ.copy()
            environment.update(GIT_TERMINAL_PROMPT="0", GCM_INTERACTIVE="never")
            output = _command(root, ["git", "ls-remote", "--exit-code", remote, "HEAD"], environment, timeout=20)
        except (RuntimeError, subprocess.SubprocessError) as error:
            raise ValueError(f"Git could not read the Menhir fork: {error}") from error
        return _pin(output, rf"^({_HASH})\tHEAD$")

    return _observe("snapshot", "Menhir", revision, remote.removesuffix(".git"), head, _SNAPSHOT, snapshot=True)


def _external_findings(root: Path) -> list[Finding]:
    notice = _read(root, NOTICE)
    release_pins = (
        ("Tree-sitter", _pin(_read(root, "tools/toolchain/highlight_qualification.py"), r'\bTREE_SITTER_VERSION = "tree-sitter ([\d.]+) '), "tree-sitter/tree-sitter"),
        ("Perfetto", _constant(root, TRACE_VIEWER, "RELEASE"), PERFETTO),
        ("SCIP reader", _pin(notice, r"from the \[v([.\d]+) release\]"), "scip-code/scip"),
        ("LLVM readers", _pin(notice, r"`clang-scan-deps` from LLVM ([.\d]+)"), "llvm/llvm-project"),
        ("Neovim", _constant(root, "tools/toolchain/lsp_clients.py", "NEOVIM_VERSION"), "neovim/neovim"),
        ("lspdev", _constant(root, "tools/toolchain/lspdev.py", "VERSION"), "phillarmonic/lspdev"),
        ("qed-bisect", _pin(notice, r"\[qed-bisect ([.\d]+)\]"), "aizelin/qed-bisect"),
        ("Sulfur", _pin(notice, r"\[Sulfur ([.\d]+)\]"), "TheoWinterhalter/rocq-sulfur"),
        ("Windows Vim", _constant(root, "tools/toolchain/lsp_clients.py", "VIM_VERSION"), "vim/vim-win32-installer"),
        ("nvim-dap", _pin(notice, r"with nvim-dap ([.\d]+)"), "mfussenegger/nvim-dap"),
    )
    snapshots = (
        ("Ante", _constant(root, ANTE_COMPARE, "ANTEREV"), ANTE),
        ("rocq-mcp-evolve", _pin(notice, r"/LLM4Rocq/rocq-mcp-evolve/blob/(" + _HASH + ")/LICENSE"), "LLM4Rocq/rocq-mcp-evolve"),
        ("rocq-read-file", _pin(notice, r"/theorem-labs/rocq-read-file/blob/(" + _HASH + ")/LICENSE"), "theorem-labs/rocq-read-file"),
        ("Ante aminicoro", _constant(root, ANTE_COMPARE, "MINICORO"), "jfecher/minicoro"),
        ("bsp.nvim", _pin(notice, r"with bsp.nvim revision\s+`(" + _HASH + ")`"), "616b2f/bsp.nvim"),
        ("yegappan/lsp", _constant(root, "tools/toolchain/lsp_clients.py", "YEGAPPAN_LSP_COMMIT"), "yegappan/lsp"),
        ("DAP schema", _constant(root, "tools/toolchain/dap_clients.py", "SPEC_REVISION"), "microsoft/debug-adapter-protocol"),
        ("SCIP schema", _pin(notice, r"/scip-code/scip/blob/(" + _HASH + ")/scip.proto"), "scip-code/scip"),
        ("Dape revision", _constant(root, "tools/toolchain/dap_clients.py", "DAPE_REVISION"), "svaante/dape"),
        ("nvim-dap revision", _constant(root, "tools/toolchain/dap_clients.py", "NEOVIM_REVISION"), "mfussenegger/nvim-dap"),
    )
    distro_pins = (
        ("Ubuntu Vim", _pin(notice, r"`([\d.:]+-\d+ubuntu[\d.]+)` packages and notices"), "noble", "vim"),
        ("Ubuntu Emacs", _pin(notice, r"packages have version `([^`]+)`"), "resolute", "emacs"),
        ("Ubuntu LLVM", _pin(notice, r"Ubuntu package revision `([^`]+)`"), "resolute", "llvm-toolchain-21"),
    )
    node = _constant(root, NODE_RUNTIME, "VERSION")
    current_emacs = _pin(notice, r"runs GNU Emacs ([.\d]+)")
    emacs = "https://ftp.gnu.org/gnu/emacs/"
    dape = "https://elpa.gnu.org/packages/dape.html"
    rust = "https://static.rust-lang.org/dist/channel-rust-nightly.toml"
    swift = "https://www.swift.org/install/"
    checks: list[Callable[[], Finding]] = [
        lambda: _oxlint_finding(root),
        lambda: _observe("qualification", "Node.js", node, f"{NODE}/index.json",
                         lambda: _node_version(node.split(".")[0])),
        lambda: _observe("qualification", "Node.js newer LTS line", node, f"{NODE}/index.json",
                         lambda: _node_version(None), "Assess compatibility across Node major versions."),
        lambda: _observe("qualification", "GNU Emacs", current_emacs, emacs, _emacs_version, _BYTE_PIN),
        lambda: _observe("qualification", "Emacs Eglot", _pin(notice, r"Eglot client, version ([.\d]+)"), emacs,
                         lambda: _emacs_library(_emacs_version(), "progmodes/eglot"), _BYTE_PIN),
        lambda: _jsonrpc(current_emacs),
        lambda: _observe("protocol", "BSP", _constant(root, "tools/toolchain/bsp.py", "VERSION"),
                         "https://github.com/build-server-protocol/build-server-protocol/releases",
                         lambda: _latest_release("build-server-protocol/build-server-protocol"), _SNAPSHOT, snapshot=True),
        lambda: _observe("qualification", "Dape", _pin(notice, r"Dape ([.\d]+) \(revision"), dape,
                         lambda: max(re.findall(r"dape-([.\d]+)\.tar", _text(dape)),
                                     key=_version_key, default=""), _BYTE_PIN),
        lambda: _observe("comparison", "Rust nightly", _constant(root, "tools/toolchain/cli/holdfast_borrow_compare.py", "NIGHTLY"),
                         rust, lambda: f"nightly-{tomllib.loads(_text(rust))['date']}", _SNAPSHOT, snapshot=True),
        lambda: _observe("comparison", "Swift", _constant(root, "tools/toolchain/swift_lending_trial.py", "VERSION"),
                         swift, _swift_version, _SNAPSHOT, snapshot=True),
        lambda: _copy_service_finding(root),
        lambda: _menhir_finding(root),
    ]
    for name, current, repo in release_pins:
        def release(name: str = name, current: str = current, repo: str = repo) -> Finding:
            return _observe("qualification", name, current, f"https://github.com/{repo}/releases",
                            lambda: _latest_release(repo), _BYTE_PIN)
        checks.append(release)
    for name, current, repo in snapshots:
        def snapshot(name: str = name, current: str = current, repo: str = repo) -> Finding:
            return _observe("snapshot", name, current, f"https://github.com/{repo}",
                            lambda: _git_revision(repo), _SNAPSHOT, snapshot=True)
        checks.append(snapshot)
    for name, current, series, source in distro_pins:
        def distro(name: str = name, current: str = current, series: str = series, source: str = source) -> Finding:
            return _observe("distribution", name, current, f"https://launchpad.net/ubuntu/{series}/+source/{source}",
                            lambda: _ubuntu_version(series, source), _BYTE_PIN)
        checks.append(distro)
    with ThreadPoolExecutor(max_workers=6) as executor:
        return [*executor.map(lambda check: check(), checks), *_node_security(node)]


def _command(root: Path, args: list[str], environment: dict[str, str], *, timeout: int,
             encoding: str = "utf-8") -> str:
    result = subprocess.run(args, cwd=root, env=environment, text=True, encoding=encoding, errors="replace",
                            stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            check=False, timeout=timeout)
    if result.returncode:
        raise ValueError(f"{args[0]} {args[1]} exited {result.returncode}: {result.stdout.strip()[-1800:]}")
    return result.stdout


def _rocq_register(root: Path) -> Finding:
    ledger = Path("tools/toolchain/solver_ledger.py")
    version = _constant(root, PROOFENV, "ROCQ_VERSION")
    reviewed = _constant(root, ledger, "REVIEWED_ROCQ_VERSION")
    revision = _constant(root, ledger, "ROCQ_REGISTER_REVISION")
    digest = _constant(root, ledger, "ROCQ_REGISTER_SHA256")
    raw = "https://raw.githubusercontent.com/rocq-prover/rocq"
    path = "dev/doc/critical-bugs.md"
    source = f"https://github.com/rocq-prover/rocq/blob/{revision}/{path}"
    finding = Finding("snapshot", "Rocq kernel advisory register", version, "", "error", source)
    if version != reviewed or not re.fullmatch(_HASH, revision):
        return replace(finding, detail=f"Review the register revision and the change from Rocq {reviewed}.")
    try:
        if sha256_bytes(get_bytes(f"{raw}/{revision}/{path}")) != digest:
            return replace(finding, detail="The pinned upstream register differs from its reviewed digest.")
        latest = sha256_bytes(get_bytes(f"{raw}/master/{path}"))
    except (OSError, ValueError) as error:
        return replace(finding, detail=str(error))
    if latest != digest:
        return replace(finding, status="manual", detail=f"Upstream register changed to SHA-256 {latest}. Reassess mitigations.")
    return replace(finding, status="current", detail=f"Reviewed register matches upstream SHA-256 {digest}.")


def _system_packages(root: Path) -> list[Finding]:
    """Read installed packages, including partial results when one name is missing."""
    packages = ("binutils", "build-essential", "gcc", "libc6-dev", "libgmp-dev", "libgmp10",
                "make", "opam", "pkg-config", "pkgconf")
    source = "tools/README.md#native-tooling"
    guest = sys.platform == "win32"
    program = shutil.which("wsl" if guest else "dpkg-query")
    location = "WSL" if guest else "host"
    unavailable = "dpkg-query unavailable"
    rows: list[Finding] = []
    observed: set[str] = set()
    if program is not None:
        command = [program, "-e", "dpkg-query"] if guest else [program]
        fields = r"-f=${Package}\t${Architecture}\t${db:Status-Status}\t${Version}\n"
        try:
            done = subprocess.run([*command, "-W", fields, *packages], cwd=root, stdin=subprocess.DEVNULL,
                                  capture_output=True, encoding="utf-8", errors="replace", check=False, timeout=15)
            if done.returncode in (0, 1):
                for line in done.stdout.splitlines():
                    parts = line.split("\t")
                    if len(parts) != 4:
                        continue
                    name, arch, status, version = parts
                    if name in packages and status == "installed" and arch and version:
                        observed.add(name)
                        rows.append(Finding("distribution", name, version, "", "ambient", source,
                                            f"{location} dpkg-query ({arch}). Check the distribution security updates."))
                if observed:
                    unavailable = "no installed package reported"
        except (OSError, subprocess.SubprocessError) as error:
            unavailable = str(error)
    missing = sorted(set(packages) - observed)
    if missing:
        rows.append(Finding("distribution", "native packages", unavailable, "", "manual", source,
                            f"{location} package versions require review for {', '.join(missing)}."))
    return rows


def _optional_proof_tools(root: Path) -> list[Finding]:
    """Read the trial harnesses' identities without importing their optional runtimes."""
    harness = "tools/toolchain/proof_harness.py"
    smt = "tools/toolchain/smt_trial.py"
    comparison = "tools/toolchain/rocq4all.py"
    notice = _read(root, NOTICE)
    note = "Optional diagnostic input. Review separately before use. "
    rows = [
        Finding("diagnostic", name, _constant(root, harness, f"PINNED_{key}_VERSION"), "", "manual", harness,
                note + "Revision " + _constant(root, harness, f"PINNED_{key}_COMMIT"))
        for name, key in (("pyrocq", "PYROCQ"), ("rocq-mcp", "ROCQ_MCP"))
    ]
    tools = cast("dict[str, dict[str, str]]", dependency_python._literal(root / smt, "PINNED_SMT_TOOLS"))
    rows.extend(Finding("diagnostic", name, record["version"], "", "manual", smt,
                        note + "SHA-256 " + record["expected_sha256"]) for name, record in tools.items())
    assets = cast("dict[str, tuple[int, str]]", dependency_python._literal(root / comparison, "ASSETS"))
    rows.extend(Finding("diagnostic", f"Rocq4All {name}", digest, "", "manual", comparison,
                        note + "SHA-256 of the external comparison asset.") for name, (_, digest) in assets.items())
    for name, pattern in (
        ("Cpc.eo", r"`Cpc\.eo` SHA-256\s+`([a-f0-9]{64})`"),
        ("cvc5 RARE", r"RARE file\s+SHA-256 `([a-f0-9]{64})`"),
        ("memprof-limits", r"`memprof-limits` ([\d.]+) under"),
        ("Equations", r"\[Equations ([\d.+]+)\]"),
    ):
        rows.append(Finding("diagnostic", name, _pin(notice, pattern), "", "manual", NOTICE.as_posix(),
                            note.strip()))
    return rows


def _ambient_findings(root: Path) -> list[Finding]:
    findings: list[Finding] = []
    tools = (*NATIVE_TOOLS, "cargo", "clang", "git", "node", "rustc", "rustup", "swiftc")
    if sys.platform == "win32":
        tools = (*tools, "wsl")
    for tool in tools:
        executable = shutil.which(tool)
        current = "unavailable in this environment"
        if executable is not None:
            try:
                encoding = "utf-16-le" if tool == "wsl" else "utf-8"
                output = _command(root, [executable, "--version"], os.environ.copy(), timeout=10, encoding=encoding)
                current = output.strip().partition("\n")[0]
            except (OSError, ValueError, subprocess.SubprocessError) as error:
                current = str(error)
        findings.append(Finding("host", tool, current, "", "ambient", "tools/README.md",
                                "The platform or local toolchain provisions this executable."))
    findings.extend(_system_packages(root))
    findings.extend(_optional_proof_tools(root))
    findings.extend((
        _rocq_register(root),
        Finding("snapshot", "FreeHold model and Sail simulator", os.environ.get("VOS_MODEL", "external producer checkout"),
                "", "manual", f"https://github.com/{FREEHOLD}/blob/main/model/README.md",
                "The producer owns the exact model revision and simulator bytes. Replay the target profile on a refresh."),
        Finding("snapshot", "FreeHold CHERI CompCert", "external producer-controlled baseline", "", "manual",
                f"https://github.com/{FREEHOLD}/blob/main/THIRD-PARTY.md",
                "A compatible producer build and replay are needed for new evidence."),
    ))
    return findings


def _replay(root: Path, commands: list[list[str]], environment: dict[str, str]) -> None:
    if (uv := dependency_python.validation_uv(root)) is not None:
        environment = {**environment, "PATH": str(uv.parent) + os.pathsep + environment.get("PATH", "")}
    for command in commands:
        _command(root, [sys.executable, "tools/run.py", *command], environment, timeout=3600)


def _validate_changes(root: Path, changes: dict[Path, str], replay: Callable[[], None]) -> None:
    originals = {path: (root / path).read_bytes() for path in changes}
    try:
        for path, value in changes.items():
            (root / path).write_text(value, encoding="utf-8", newline="\n")
        replay()
    except BaseException:
        for path, value in originals.items():
            (root / path).write_bytes(value)
        raise


def _compare_license(package: str, old: str, new: str) -> None:
    source = {"dune": ("ocaml/dune", "LICENSE.md"), "ocaml-base-compiler": ("ocaml/ocaml", "LICENSE")}
    repo, filename = source[package]
    url = f"https://raw.githubusercontent.com/{repo}"
    if get_bytes(f"{url}/{old}/{filename}") != get_bytes(f"{url}/{new}/{filename}"):
        raise ValueError(f"{package} license changed; review the selected upstream license before upgrading")


def _compiler_packages(lock: str, installed: dict[str, str]) -> set[str]:
    # opam exports the compiler's virtual build dependency under installed.
    metadata = {name for name, version in _COMPILER_METADATA.items() if installed.get(name) == version}
    return set(_section(lock, "compiler")) | metadata


def _switch_plan(name: str, lock: str, selected: dict[str, str]) -> tuple[str, str, dict[str, str], list[str]]:
    previous = _section(lock, "installed")
    roots = _section(lock, "roots")
    compiler = selected.get("ocaml-base-compiler", previous["ocaml-base-compiler"])
    compiler_members = _compiler_packages(lock, previous) - {_OCAML_COMPILER}
    expected = {package: selected.get(package, version) for package, version in previous.items()
                if compiler == previous["ocaml-base-compiler"] or package not in compiler_members}
    proof_version = "" if name == "menhir" else f"-{roots['rocq-core']}"
    switch = f"holdfast-{name}{proof_version}-ocaml-{compiler}"
    atoms = [f"{package}.{version}" for package, version in expected.items() if package not in compiler_members]
    return switch, compiler, expected, atoms


def _preflight_switch(root: Path, opam: str, name: str, lock: str, selected: dict[str, str],
                      environment: dict[str, str]) -> None:
    switch, _, _, atoms = _switch_plan(name, lock, selected)
    if not (Path(environment["OPAMROOT"]) / switch).is_dir():
        _command(root, [opam, "switch", "create", switch, "--empty", "--no-switch", "--yes"],
                 environment, timeout=60)
    _command(root, [opam, "install", *atoms, "--switch", switch, "--dry-run", "--no-depexts",
                    "--require-checksums", "--yes"], environment, timeout=180)


def _check_switch_export(name: str, lock: str, expected: dict[str, str], generated: str) -> None:
    previous = _section(lock, "installed")
    installed = _section(generated, "installed")
    roots = _section(lock, "roots")
    if (set(installed) - _compiler_packages(generated, installed) != set(previous) - _compiler_packages(lock, previous)
            or any(installed.get(package) != version for package, version in expected.items())
            or _section(generated, "roots") != {package: installed[package] for package in roots}):
        raise ValueError(f"the exported {name} switch differs from the expected root or dependency closure")


def _build_switch(root: Path, opam: str, name: str, lock: str, selected: dict[str, str],
                  directory: Path, environment: dict[str, str]) -> str:
    switch, compiler, expected, atoms = _switch_plan(name, lock, selected)
    _command(root, [opam, "install", *atoms, "--switch", switch, "--no-depexts", "--require-checksums", "--yes"],
             environment, timeout=3600)
    _command(root, [opam, "switch", "set-invariant", f"ocaml-base-compiler.{compiler}", "--switch", switch, "--yes"],
             environment, timeout=60)
    previous = _section(lock, "installed")
    roots = _section(lock, "roots")
    compiler_members = _compiler_packages(lock, previous) - {_OCAML_COMPILER}
    transient = sorted(set(expected) - set(roots) - compiler_members)
    if transient:
        _command(root, [opam, "install", "--unset-root", *transient, "--switch", switch, "--no-depexts", "--yes"],
                 environment, timeout=60)
    exported = directory / f"{name}.lock"
    _command(root, [opam, "switch", "export", str(exported), "--switch", switch], environment, timeout=60)
    generated = exported.read_text(encoding="utf-8")
    _check_switch_export(name, lock, expected, generated)
    return generated


def _opam_attempts(selected: dict[Path, dict[str, str]]) -> list[dict[Path, dict[str, str]]]:
    attempts = []
    for compiler_switches in ({"menhir", "rocq"}, {"menhir"}, {"rocq"}, set()):
        attempt = {
            path: {package: version for package, version in pins.items()
                   if package != _OCAML_COMPILER or path.stem in compiler_switches}
            for path, pins in selected.items()
        }
        if any(attempt.values()) and attempt not in attempts:
            attempts.append(attempt)
    return attempts


def _opam_compiler_changes(root: Path, locks: dict[Path, str],
                           attempt: dict[Path, dict[str, str]]) -> dict[Path, str]:
    changes: dict[Path, str] = {}
    guide = Path("tools/README.md")
    for path, pins in attempt.items():
        if (compiler := pins.get(_OCAML_COMPILER)) is None:
            continue
        kind = path.stem
        old_switch, previous, _, _ = _switch_plan(kind, locks[path], {})
        new_switch, _, _, _ = _switch_plan(kind, locks[path], pins)
        constant = f"{kind.upper()}_OCAML_VERSION"
        license_text = f"[{kind.capitalize()} OCaml {previous} license](https://github.com/ocaml/ocaml/blob/{previous}/LICENSE)"
        for owner, old in ((PROOFENV, f'{constant} = "{previous}"'), (NOTICE, license_text), (guide, old_switch)):
            text = changes[owner] if owner in changes else _read(root, owner)
            if old not in text:
                raise ValueError(f"{owner} does not record the old {kind} compiler")
            replacement = new_switch if owner == guide else old.replace(previous, compiler)
            changes[owner] = text.replace(old, replacement)
    return changes


def _applied_opam_findings(locks: dict[Path, str], findings: list[Finding],
                           attempt: dict[Path, dict[str, str]]) -> list[Finding]:
    installed = {path: _section(lock, "installed") for path, lock in locks.items()}
    result = []
    for row in findings:
        if row.category != "opam" or row.status != "outdated":
            continue
        package = _OCAML_COMPILER if row.name in _OCAML_VERSIONED else row.name
        scope = [path for path, pins in installed.items() if pins.get(row.name) == row.current]
        updated = [path for path in scope if attempt[path].get(package) == row.latest]
        if not updated:
            continue
        selected = ", ".join(path.stem for path in updated)
        result.append(replace(row, status="applied", detail=f"Upgraded {selected}. Both isolated switches replayed."))
        if kept := ", ".join(path.stem for path in scope if path not in updated):
            result.append(replace(row, status="manual", detail=f"Retained in {kept}. See candidate replay findings."))
    return result


def opam_environment(directory: Path) -> dict[str, str]:
    """Build the isolated switch and proof-cache environment used for candidate validation."""
    environment = {key: value for key, value in os.environ.items()
                   if not key.startswith("OPAM") and key not in {"VOS_ROCQ", "VOS_ROCQCHK"}}
    environment.update(OPAMROOT=str(directory / "opam"), OPAMCOLOR="never",
                       OPAMJOBS=str(min(os.process_cpu_count() or 1, 4)), VOS_BUILD_ROOT=str(directory / "build"))
    return environment


def _opam_upgrade(root: Path, locks: dict[Path, str], findings: list[Finding],
                  opam_workspace: Path | None) -> list[Finding]:
    candidates = [row for row in findings if row.category == "opam" and row.status == "outdated"
                  and row.name in _OPAM_UPGRADE]
    if not candidates:
        return []
    opam = shutil.which("opam")
    if sys.platform != "linux" or opam is None or any(shutil.which(tool) is None for tool in NATIVE_TOOLS):
        return [Finding("opam", "upgrade", "", "", "manual", f"{OPAM}/doc/Install.html",
                        "Run the applying audit in Linux or WSL with opam, make, cc, pkg-config, and readelf.")]
    licensed: dict[tuple[str, str], str] = {}
    result: list[Finding] = []
    for candidate in candidates:
        try:
            _compare_license(candidate.name, candidate.current, candidate.latest)
        except ValueError as error:
            result.append(replace(candidate, status="manual", detail=str(error)))
        else:
            licensed[candidate.name, candidate.current] = candidate.latest
    if not licensed:
        return result
    opam_locks = [Path("tools/opam") / name for name in ("menhir.lock", "rocq.lock")]
    if set(locks) != set(opam_locks):
        return [*result, Finding("opam", "upgrade", "", "", "manual", OPAM,
                                 "The tracked opam switch set changed. Map its runtime selectors and replay commands first.")]
    selected = {path: {name: licensed[name, version] for name, version in _section(locks[path], "installed").items()
                       if (name, version) in licensed} for path in opam_locks}
    workspace = (nullcontext(opam_workspace) if opam_workspace is not None
                 else tempfile.TemporaryDirectory(prefix="holdfast-opam-audit-", dir=Path.home()))
    with workspace as tmp:
        directory = Path(tmp)
        directory.mkdir(exist_ok=True)
        environment = opam_environment(directory)
        try:
            if not (directory / "opam" / "config").is_file():
                _command(root, [opam, "init", "--bare", "--no-setup", "--yes", "default", OPAM],
                         environment, timeout=180)
        except (OSError, ValueError, subprocess.SubprocessError) as error:
            return [*result, Finding("opam", "isolated solver", "", "", "error", OPAM, str(error))]
        for attempt in _opam_attempts(selected):
            candidate = ", ".join(f"{path.stem} {name}.{version}" for path, pins in attempt.items()
                                  for name, version in pins.items())
            try:
                for path in opam_locks:
                    _preflight_switch(root, opam, path.stem, locks[path], attempt[path], environment)
                changes = {path: _build_switch(root, opam, path.stem, locks[path], attempt[path], directory, environment)
                           for path in opam_locks}
                changes.update(_opam_compiler_changes(root, locks, attempt))
                _validate_changes(root, changes, lambda: _replay(root, [
                    ["holdfast-parser", "support"], ["holdfast-parser", "syntax-campaigns"],
                    ["holdfast-parser", "elaborate-qualify"], ["test", "--require-toolchain"],
                ], environment))
            except (OSError, ValueError, subprocess.SubprocessError) as error:
                result.append(Finding("opam", "candidate replay", "", candidate, "manual", OPAM, str(error)))
            else:
                result.extend(_applied_opam_findings(locks, findings, attempt))
                break
    return result


def _node_archive(version: str) -> tuple[str, bytes, dict[str, bytes]]:
    prefix = f"node-{version}-linux-arm64"
    filename = f"{prefix}.tar.xz"
    checksums = _text(f"{NODE}/{version}/SHASUMS256.txt")
    digest = _pin(checksums, rf"^([a-f0-9]{{64}})\s+\*?{re.escape(filename)}\s*$")
    archive = get_bytes(f"{NODE}/{version}/{filename}", limit=60_000_000)
    if sha256_bytes(archive) != digest:
        raise ValueError("Node archive does not match the upstream published checksum")
    with tarfile.open(fileobj=BytesIO(archive), mode="r:xz") as members:
        def release_file(name: str, limit: int) -> bytes:
            entry = members.getmember(f"{prefix}/{name}")
            if not entry.isfile() or not 0 < entry.size <= limit or (stream := members.extractfile(entry)) is None:
                raise ValueError(f"Node archive lacks a valid {name}")
            return stream.read()

        notice = release_file("LICENSE", 1_000_000)[:2500]
        if b"Permission is hereby granted" not in notice or b'THE SOFTWARE IS PROVIDED "AS IS"' not in notice:
            raise ValueError("Node release's primary MIT grant needs review")
        headers = {name: release_file(f"include/node/{name}", 1_000_000) for name in node_runtime.HEADERS}
        return digest, release_file("bin/node", 200_000_000), headers


def _syntax_packages(inputs: Path, notice: str) -> dict[str, Path]:
    """Prefer a directory for the exact staged pin. The qualifier checks its contents."""
    packages = {}
    for name, version in dependency_browser.syntax_versions(notice).items():
        versioned = inputs / f"{name}-{version}"
        packages[name] = versioned if versioned.is_dir() else inputs / name
    return packages


def _node_header_pins(owner: str, headers: dict[str, bytes]) -> str:
    for name, digest in node_runtime.HEADERS.items():
        pin = f'"{name}": "{digest}"'
        if owner.count(pin) != 1:
            raise ValueError(f"Node-API header pin moved for {name}")
        owner = owner.replace(pin, f'"{name}": "{sha256_bytes(headers[name])}"')
    return owner


def _node_upgrade(root: Path, origin: Path, finding: Finding, environment: dict[str, str]) -> Finding:
    if sys.platform != "linux" or platform.machine() not in {"aarch64", "arm64"}:
        return replace(finding, status="manual", detail="Node replay requires the pinned Linux ARM64 lane.")
    inputs = origin / "out" / "highlight-consumers"
    tree_sitter = shutil.which("tree-sitter")
    if tree_sitter is None and (inputs / "tree-sitter").is_file():
        tree_sitter = str(inputs / "tree-sitter")
    try:
        notice = _read(root, NOTICE)
        packages = _syntax_packages(inputs, notice)
        if tree_sitter is None or not all(path.is_dir() for path in packages.values()):
            return replace(finding, status="manual", detail="Provision the pinned Tree-sitter CLI and both syntax consumer packages in out/highlight-consumers.")
        archive_digest, executable, headers = _node_archive(finding.latest)
        machine_digest = sha256_bytes(executable)
        current_digest = _constant(root, NODE_RUNTIME, "LINUX_ARM64_SHA256")
        owner = _read(root, NODE_RUNTIME).replace(finding.current, finding.latest).replace(current_digest, machine_digest)
        owner = _node_header_pins(owner, headers)
        current_archive_digest = _pin(notice, r"give archive\s+SHA-256 `([a-f0-9]{64})`")
        docs = notice.replace(finding.current.removeprefix("v"), finding.latest.removeprefix("v"))
        docs = docs.replace(current_archive_digest, archive_digest).replace(current_digest, machine_digest)
        with tempfile.TemporaryDirectory(prefix="holdfast-node-audit-") as tmp:
            directory = Path(tmp)
            include = directory / "include" / "node"
            include.mkdir(parents=True)
            for name, content in headers.items():
                (include / name).write_bytes(content)
            node = directory / "bin" / "node"
            node.parent.mkdir()
            node.write_bytes(executable)
            node.chmod(0o700)
            node_environment = {**environment, "PATH": str(node.parent) + os.pathsep + environment.get("PATH", "")}
            commands = [
                ["holdfast-parser", "qualify-web"],
                ["holdfast-parser", "check-hosted-rain", "--node", str(node)],
                ["holdfast-parser", "qualify-source-maps", "--node", str(node)],
                ["holdfast-highlight", "qualify", "--tree-sitter", tree_sitter,
                 "--textmate-package", str(packages["vscode-textmate"]),
                 "--oniguruma-package", str(packages["vscode-oniguruma"]),
                 "--node", str(node), "--output", str(root / "out" / "dependency-audit-node.json")],
            ]
            _validate_changes(root, {NODE_RUNTIME: owner, NOTICE: docs}, lambda: _replay(root, commands, node_environment))
    except (KeyError, OSError, ValueError, subprocess.SubprocessError, tarfile.TarError) as error:
        return replace(finding, status="manual", detail=str(error))
    return replace(finding, status="applied", detail="Verified archive and headers. Replayed web output, rain gauge, source maps and syntax.")


def _perfetto_target() -> str:
    machine = platform.machine().lower()
    if sys.platform == "linux":
        return {"x86_64": "linux-amd64", "aarch64": "linux-arm64"}.get(machine, "")
    return "windows-amd64" if sys.platform == "win32" and machine in {"amd64", "arm64"} else ""


def _perfetto_hashes(version: str, targets: list[str]) -> dict[str, str]:
    revision = _git_revision(PERFETTO)
    source = f"https://raw.githubusercontent.com/{PERFETTO}/{revision}/python/perfetto/prebuilts/manifests/trace_processor_shell.py"
    manifest = _text(source)
    hashes: dict[str, str] = {}
    for target in targets:
        archive = _perfetto_url(version, target)
        match = re.search(rf"'arch':\s*'{target}'[^{{}}]*'url':\s*'{re.escape(archive)}'[^{{}}]*'sha256':\s*'([a-f0-9]{{64}})'", manifest)
        if match is None:
            raise ValueError(f"Perfetto has not published the {version} executable hash for {target}")
        hashes[target] = cast("str", match.group(1))
    return hashes


def _perfetto_url(version: str, target: str) -> str:
    extension = ".exe" if target.startswith("windows") else ""
    return f"{PERFETTO_FILES}/{version}/{target}/trace_processor_shell{extension}"


def _perfetto_license_terms(data: bytes) -> bytes:
    # Perfetto moved the same syntaqlite bridge files. Preserve every notice
    # and compare their text while accounting for that source directory move.
    return data.replace(b"Files: src/trace_processor/perfetto_sql/syntaqlite/syntaqlite_perfetto.{c, h}",
                        b"Files: src/perfetto_sql/syntaqlite/syntaqlite_perfetto.{c, h}")


def _perfetto_upgrade(root: Path, finding: Finding, environment: dict[str, str]) -> Finding:
    target = _perfetto_target()
    if not target:
        return replace(finding, status="manual", detail="Run the Perfetto replay on a pinned Windows or Linux target.")
    version = f"v{finding.latest.removeprefix('v')}"
    try:
        notice = _read(root, NOTICE)
        owner = _read(root, TRACE_VIEWER)
        pins = dict(re.findall(r'^    "((?:windows|linux)-[a-z0-9]+)": "([a-f0-9]{64})",$', owner, re.MULTILINE))
        if target not in pins:
            return replace(finding, status="manual", detail=f"The Perfetto pin table lacks the {target} replay target.")
        revision = _git_revision(PERFETTO, version)
        old_rev = _constant(root, TRACE_VIEWER, "REVISION")
        current_license = _pin(notice, r"\[LICENSE\]\(https://github.com/google/perfetto/blob/[^/]+/LICENSE\)\s+has SHA-256\s+`([a-f0-9]{64})`")
        old_license = get_bytes(f"https://raw.githubusercontent.com/{PERFETTO}/{old_rev}/LICENSE")
        if sha256_bytes(old_license) != current_license:
            return replace(finding, status="error", detail="Perfetto's current notice hash disagrees with its pinned source revision.")
        candidate_license = get_bytes(f"https://raw.githubusercontent.com/{PERFETTO}/{revision}/LICENSE")
        if _perfetto_license_terms(candidate_license) != _perfetto_license_terms(old_license):
            return replace(finding, status="manual", detail="Perfetto's upstream license or bundled notices changed and need review.")
        hashes = _perfetto_hashes(version, list(pins))
        url = _perfetto_url(version, target)
        binary = get_bytes(url, limit=20_000_000)
        if sha256_bytes(binary) != hashes[target]:
            return replace(finding, status="error", detail="The Perfetto executable differs from the publisher's hash.")
        changes: dict[Path, str] = {}
        license_digest = sha256_bytes(candidate_license)
        for path, raw in ((TRACE_VIEWER, owner), (NOTICE, notice)):
            updated = raw.replace(finding.current, version).replace(old_rev, revision).replace(current_license, license_digest)
            for arch, digest in pins.items():
                updated = updated.replace(digest, hashes[arch])
            changes[path] = updated
        with tempfile.TemporaryDirectory(prefix="holdfast-perfetto-audit-") as tmp:
            directory = Path(tmp)
            executable = directory / url.rsplit("/", 1)[-1]
            executable.write_bytes(binary)
            if sys.platform != "win32":
                executable.chmod(0o700)
            commands = [["holdfast", f"trace-qualify-{prefix}viewer", "--trace-processor", str(executable),
                         "--output", str(directory / f"{prefix}trace.json")] for prefix in ("", "packet-")]
            _validate_changes(root, changes, lambda: _replay(root, commands, environment))
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        return replace(finding, status="manual", detail=str(error))
    return replace(finding, status="applied", detail=f"Verified the publication hashes and replayed both consumers on {target}.")


def review(root: Path, *, apply: bool, origin: Path | None = None, opam_workspace: Path | None = None) -> list[Finding]:
    """Review locked native packages, runtime tools and qualified external bytes."""
    locks = {path.relative_to(root): path.read_text(encoding="utf-8")
             for path in sorted((root / "tools" / "opam").glob("*.lock"))}
    if not locks:
        raise ValueError("no opam switch locks were found")
    findings = _opam_findings(locks) + _external_findings(root) + _ante_cargo_findings(root) + _ambient_findings(root)
    if not apply:
        return findings
    upgrades = _opam_upgrade(root, locks, findings, opam_workspace)
    environment = (
        opam_environment(opam_workspace)
        if opam_workspace is not None and any(row.status == "applied" for row in upgrades)
        else os.environ.copy()
    )
    if node := next((row for row in findings if row.name == "Node.js" and row.status == "outdated"), None):
        upgrades.append(_node_upgrade(root, origin or root, node, environment))
    if perfetto := next((row for row in findings if row.name == "Perfetto" and row.status == "outdated"), None):
        upgrades.append(_perfetto_upgrade(root, perfetto, environment))
    superseded = {(row.category, row.name, row.current) for row in upgrades if row.current}
    return [row for row in findings if row.status != "outdated"
            or (row.category, row.name, row.current) not in superseded] + upgrades
