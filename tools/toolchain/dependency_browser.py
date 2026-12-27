# SPDX-License-Identifier: Apache-2.0
"""Audit npm packages and rebuild verified playground assets for dependency updates."""

import base64
import concurrent.futures
import hashlib
import json
import operator
import os
import platform
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
from dataclasses import dataclass, replace
from functools import lru_cache
from html import unescape
from pathlib import Path
from typing import Any
from urllib.parse import quote

from toolchain import dependency_python, site_monaco
from toolchain.dependency_audit import (
    OSV,
    Finding,
    get_bytes,
    get_json,
    github_refs,
    github_release,
    osv,
)
from toolchain.hashing import file_sha256, sha256_bytes

_CATEGORY = "browser/npm"
_REGISTRY = "https://registry.npmjs.org"
_VERSION = re.compile(r"\d+\.\d+\.\d+(?:-[0-9A-Za-z.-]+)?")
_STABLE = re.compile(r"\d+\.\d+\.\d+")
_MONACO = "monaco-editor"
_SANITIZER = "dompurify"
_BABEL = "@babel/helpers"
_DIFF = "@vscode/diff"
_CODICONS = "@vscode/codicons"
_OCTICONS = "@primer/octicons"
_SYNTAX = {
    "vscode-textmate": ("release/main.js", "LICENSE.md"),
    "vscode-oniguruma": ("release/main.js", "release/onig.wasm", "LICENSE.txt", "NOTICES.txt"),
}
_NOTICES = {"DOMPurify-LICENSE.txt": _SANITIZER, "babel-LICENSE.txt": _BABEL, "VSCode-Diff-LICENSE.txt": _DIFF}
_MAINTAINERS = {
    _MONACO: "microsoft/monaco-editor",
    _SANITIZER: "cure53/DOMPurify",
    "marked": "markedjs/marked",
    "esbuild": "evanw/esbuild",
}
_OWNED = "tools/toolchain/site_monaco.py"
_RELATIONS = {"": operator.eq, "=": operator.eq, "<": operator.lt, "<=": operator.le,
              ">": operator.gt, ">=": operator.ge}
_COMPARISON = re.compile(rf"(<=|>=|[<>=])?\s*({_VERSION.pattern})(?=[\s,]|$)")
_ADVISORY = r"GHSA-[a-z0-9]{4}-[a-z0-9]{4}-[a-z0-9]{4}"
_ADVISORY_FIELDS = re.compile(
    r">Package</h2>(.*?)>Affected versions</h2>\s*<div[^>]*>(.*?)</div>"
    r".*?>Patched versions</h2>\s*<div[^>]*>(.*?)</div>", re.DOTALL,
)


def _metadata_url(package: str, version: str) -> str:
    return f"{_REGISTRY}/{quote(package, safe='')}/{version}"


@dataclass(frozen=True)
class _Release:
    name: str
    version: str
    metadata: dict[str, Any]

    def archive(self, destination: Path, *, expected_sha256: str = "") -> str:
        dist = self.metadata.get("dist")
        archive_name = self.name.rsplit("/", maxsplit=1)[-1]
        url = f"{_REGISTRY}/{self.name}/-/{archive_name}-{self.version}.tgz"
        if (not isinstance(dist, dict) or dist.get("tarball") != url
                or not isinstance(dist.get("integrity"), str)
                or not dist["integrity"].startswith("sha512-")):
            raise ValueError(f"{self.name} {self.version} lacks exact npm archive integrity metadata")
        body = get_bytes(url, limit=site_monaco._ARCHIVE_LIMIT)
        if hashlib.sha512(body).digest() != base64.b64decode(dist["integrity"][7:], validate=True):
            raise ValueError(f"{self.name} {self.version} npm archive failed SHA-512 verification")
        digest = sha256_bytes(body)
        if expected_sha256 and digest != expected_sha256:
            raise ValueError(f"{self.name} {self.version} differs from the recorded archive")
        destination.write_bytes(body)
        return digest


def _release(package: str, version: str) -> _Release:
    metadata = get_json(_metadata_url(package, version))
    actual = metadata.get("version")
    if (metadata.get("name") != package or not isinstance(actual, str)
            or not _VERSION.fullmatch(actual) or (_VERSION.fullmatch(version) and actual != version)):
        raise ValueError(f"unexpected npm metadata identity for {package}@{version}")
    return _Release(package, actual, metadata)


def _monaco_dependencies(release: _Release) -> dict[str, str]:
    items = release.metadata.get("dependencies")
    if not isinstance(items, dict) or any(
        not isinstance(name, str) or not isinstance(version, str) or not _VERSION.fullmatch(version)
        for name, version in items.items()
    ):
        raise ValueError("Monaco has dependencies without exact auditable versions")
    return dict(items)


def _babel_lock(sanitizer: str) -> str:
    return f"https://raw.githubusercontent.com/cure53/DOMPurify/{sanitizer}/package-lock.json"


def _babel_version(sanitizer: str) -> str:
    lock = get_json(_babel_lock(sanitizer))
    packages = lock.get("packages")
    if lock.get("name") != _SANITIZER or lock.get("version") != sanitizer or not isinstance(packages, dict):
        raise ValueError("DOMPurify lock does not identify the selected release")
    helper = packages.get(f"node_modules/{_BABEL}")
    version = helper.get("version") if isinstance(helper, dict) else None
    if not isinstance(version, str) or not _VERSION.fullmatch(version):
        raise ValueError("DOMPurify lock does not identify an exact Babel helper version")
    distribution = _release(_BABEL, version).metadata.get("dist")
    integrity = helper.get("integrity") if isinstance(helper, dict) else None
    if (not isinstance(distribution, dict) or not isinstance(integrity, str) or not integrity.startswith("sha512-")
            or distribution.get("integrity") != integrity):
        raise ValueError("Babel helper integrity differs from DOMPurify's release lock")
    return version


def _source_pin(source: str, expression: str) -> str:
    matches = list(re.finditer(expression, source))
    if len(matches) != 1:
        raise ValueError(f"expected a unique browser pin matching {expression}")
    return str(matches[0].group(1))


def _version_pin(source: str, name: str) -> str:
    return _source_pin(source, rf'(?m)^{name} = "([^"]+)"$')


def _literal_change(source: str, old: str, new: str) -> str:
    if source.count(old) != 1:
        raise ValueError(f"expected a unique upgrade target for {old}")
    return source.replace(old, new, 1)


def syntax_versions(notice: str) -> dict[str, str]:
    """Read the staged syntax consumer versions for both browser and Node qualification."""
    return {name: _source_pin(notice, rf"\[\x60{name}\x60 \x60([\d.]+)\x60\]") for name in _SYNTAX}


def _current_packages(root: Path, source: str) -> dict[str, str]:
    notice = (root / "THIRD-PARTY.md").read_text(encoding="utf-8")
    mark = _source_pin((root / "docs/github.svg").read_text(encoding="utf-8"),
                       r"Primer Octicons mark-github-16 \(v([\d.]+)\)")
    return {
        _MONACO: _version_pin(source, "MONACO_VERSION"),
        "esbuild": _version_pin(source, "ESBUILD_VERSION"),
        _SANITIZER: _version_pin(source, "_DOMPURIFY_VERSION"),
        _BABEL: _version_pin(source, "_BABEL_VERSION"),
        _DIFF: _version_pin(source, "_DIFF_VERSION"),
        _OCTICONS: mark,
        **syntax_versions(notice),
    }


def _version_review(package: str, current: str) -> tuple[Finding, _Release | None]:
    tag = "next" if package in {_DIFF, _CODICONS} else "latest"
    source = _metadata_url(package, tag)
    try:
        release = _release(package, tag)
    except (OSError, ValueError) as error:
        return Finding(_CATEGORY, package, current, "", "error", source, str(error)), None
    detail = ""
    if package in {_DIFF, _CODICONS}:
        detail = "Monaco selects the bundled revision. The upstream npm next tag is shown."
    elif package == _BABEL:
        detail = "DOMPurify's release lock selects the helper. The sanitizer bundles iterator and generator helpers."
    elif package in {"marked", "vscode-oniguruma", "vscode-textmate"}:
        detail = ("Monaco selects the embedded Marked version." if package == "marked"
                  else "Upgrade requires exact archive and runtime hashes and native syntax qualification.")
    status = "outdated" if _version_order(release.version) > _version_order(current) else "current"
    return Finding(_CATEGORY, package, current, release.version, status, source, detail), release


def _version_order(version: str) -> tuple[tuple[int, ...], bool, tuple[tuple[bool, int, str], ...]]:
    base, separator, suffix = version.partition("-")
    identifiers = tuple((False, int(part), "") if part.isdecimal() else (True, 0, part)
                        for part in suffix.split("."))
    return tuple(map(int, base.split("."))), not separator, identifiers


def _in_range(version: str, expression: str) -> bool:
    expression = expression.replace("≤", "<=").replace("≥", ">=").strip()
    first, separator, last = expression.partition(" through ")
    if separator:
        expression = f">={first}, <={last}"
    if "||" in expression:
        return any(_in_range(version, alternative) for alternative in expression.split("||"))
    if "," in expression and all(_VERSION.fullmatch(part.strip()) for part in expression.split(",")):
        return version in {part.strip() for part in expression.split(",")}
    matches = list(_COMPARISON.finditer(expression))
    if not matches or _COMPARISON.sub("", expression).strip(" ,"):
        raise ValueError(f"unrecognized npm advisory range {expression!r}")
    current = _version_order(version)
    return all(_RELATIONS[str(match[1] or "")](current, _version_order(str(match[2]))) for match in matches)


type AdvisoryFields = tuple[str, str, str, str, str]


def _api_advisories(repository: str) -> tuple[AdvisoryFields, ...]:
    source = f"https://api.github.com/repos/{repository}/security-advisories?per_page=100&state=published"
    data = json.loads(get_bytes(source))
    if not isinstance(data, list) or len(data) >= 100:
        raise ValueError(f"{repository} advisory feed was incomplete")
    fields = []
    for record in data:
        for advisory in record["vulnerabilities"]:
            affected = advisory["package"]
            if affected["ecosystem"] == "npm":
                fields.append((str(record["ghsa_id"]), str(record["html_url"]), str(affected["name"] or "").lower(),
                               str(advisory["vulnerable_version_range"]), str(advisory.get("patched_versions") or "")))
    return tuple(fields)


def _rendered_advisory(url: str) -> tuple[AdvisoryFields, ...]:
    html = get_bytes(url).decode("utf-8")
    fields = []
    packages = list(_ADVISORY_FIELDS.finditer(html))
    if not packages:
        raise ValueError(f"{url} omitted its displayed advisory ranges")
    for entry in packages:
        package, affected, patched = (str(part) for part in entry.groups())
        if "No package listed" in package:
            name = ""
        elif "ecosystem%3anpm" not in package.lower() and re.search(r"ecosystem%3A[\w-]+", package, re.IGNORECASE):
            continue
        else:
            name = _source_pin(package, r'<span class="f4 color-fg-default text-bold">([^<]+)</span>')
        fields.append((url.rsplit("/", maxsplit=1)[-1], url, unescape(name).lower(),
                       unescape(affected).strip(), unescape(patched).strip()))
    return tuple(fields)


def _rendered_advisories(repository: str) -> tuple[AdvisoryFields, ...]:
    path = f"/{repository}/security/advisories"
    source = f"https://github.com{path}"
    hrefs: set[str] = set()
    for page in range(1, 11):
        html = get_bytes(source if page == 1 else f"{source}?page={page}").decode("utf-8")
        entries = {str(url) for url in re.findall(rf'href="({re.escape(path)}/{_ADVISORY})"', html, re.IGNORECASE)}
        if not entries and page == 1 and "There aren't any published security advisories" in unescape(html):
            return ()
        if not entries or entries & hrefs:
            raise ValueError(f"{repository} rendered advisory index was incomplete")
        hrefs.update(entries)
        if f'{path}?page={page + 1}">Next</a>'.casefold() not in html.casefold():
            with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
                records = pool.map(_rendered_advisory, (f"https://github.com{href}" for href in sorted(hrefs)))
                return tuple(entry for result in records for entry in result)
    raise ValueError(f"{repository} rendered advisory index exceeded the pagination bound")


@lru_cache(maxsize=len(_MAINTAINERS))
def _published_advisories(repository: str) -> tuple[AdvisoryFields, ...]:
    try:
        return _api_advisories(repository)
    except ValueError:
        return _rendered_advisories(repository)


def _maintainer_advisories(name: str, version: str) -> dict[str, str]:
    found = {}
    for identifier, url, package, affected, patched in _published_advisories(_MAINTAINERS[name]):
        if package not in {"", name} or (patched.startswith(">=") and _in_range(version, patched)):
            continue
        if _in_range(version, affected):
            found[identifier] = url
    return found


def _advisories(packages: dict[str, str]) -> list[Finding]:
    findings = []
    try:
        records = osv("npm", list(packages.items()))
        findings.append(Finding(_CATEGORY, "npm advisory coverage", str(len(packages)), "", "current", OSV,
                                f"Queried OSV for all {len(packages)} inventoried exact npm versions."))
    except ValueError as error:
        records = {}
        findings.append(Finding(_CATEGORY, "npm advisory coverage", "", "", "error", OSV, str(error)))
    for name, version in packages.items():
        known = {advisory: f"https://osv.dev/vulnerability/{advisory}" for advisory in records.get((name, version), ())}
        if name in _MAINTAINERS:
            try:
                known.update(_maintainer_advisories(name, version))
            except (OSError, ValueError, KeyError, TypeError) as error:
                source = f"https://github.com/{_MAINTAINERS[name]}/security/advisories"
                findings.append(Finding(_CATEGORY, f"{name} advisory coverage", version, "", "error",
                                        source, str(error)))
        findings.extend(Finding(_CATEGORY, name, version, "", "security", source,
                                f"{advisory} affects the checked package version.")
                        for advisory, source in known.items())
    return findings


def _codicons(monaco: str) -> str:
    raw = "https://raw.githubusercontent.com/microsoft"
    metadata = get_json(f"{raw}/monaco-editor/v{monaco}/package.json")
    revision = str(metadata.get("vscodeRef", ""))
    if not re.fullmatch("[0-9a-f]{40}", revision):
        raise ValueError("Monaco release does not identify its upstream VS Code source")
    lock = get_bytes(f"{raw}/vscode/{revision}/pnpm-lock.yaml").decode("utf-8")
    importers = re.findall(r"(?ms)^  \.:\n(.*?)(?=^\S|^  \S|\Z)", lock)
    importer = "\n".join(importers)
    version = _source_pin(importer, r"(?m)^      '@vscode/codicons':\n"
                         r"        specifier:[^\n]+\n        version: ([^\s]+)$")
    if not _VERSION.fullmatch(version):
        raise ValueError("VS Code lockfile does not give an exact Codicons edition")
    return version


def _oniguruma(version: str) -> Finding:
    source = "https://github.com/kkos/oniguruma/releases/latest"
    try:
        listing = get_bytes(f"https://github.com/microsoft/vscode-oniguruma/tree/v{version}/deps").decode("utf-8")
        revisions = {str(revision) for revision in re.findall(
            r'"path":"deps/oniguruma","contentType":"submodule","submoduleUrl":"/kkos/oniguruma/tree/([0-9a-f]{40})"',
            listing,
        )}
        if len(revisions) != 1:
            return Finding(_CATEGORY, "Oniguruma engine", "", "", "error", source,
                           "The wrapper source omits a unique Oniguruma revision.")
        revision = revisions.pop()
        header = get_bytes(
            f"https://raw.githubusercontent.com/kkos/oniguruma/{revision}/src/oniguruma.h").decode("utf-8")
        current = ".".join(_source_pin(header, rf"(?m)^#define\s+ONIGURUMA_VERSION_{key}\s+(\d+)$")
                           for key in ("MAJOR", "MINOR", "TEENY"))
        latest = github_release("kkos/oniguruma")[0].removeprefix("v")
        return Finding(_CATEGORY, "Oniguruma engine", current, latest,
                       "outdated" if latest != current else "current", source,
                       f"Wrapper source gitlink {revision}. A reviewed Wasm build belongs to the wrapper.")
    except (OSError, ValueError, KeyError, TypeError) as error:
        return Finding(_CATEGORY, "Oniguruma engine", "", "", "error", source, str(error))


def _extension_engine(root: Path) -> Finding:
    manifest = root / "tools/editor/textmate/package.json"
    source = "https://update.code.visualstudio.com/api/releases/stable"
    try:
        package = json.loads(manifest.read_text(encoding="utf-8"))
        constraint = str(package["engines"]["vscode"])
        releases = json.loads(get_bytes(source))
        if not isinstance(releases, list) or not releases or not isinstance(releases[0], str) \
                or not _STABLE.fullmatch(releases[0]):
            return Finding(_CATEGORY, "VS Code extension host", constraint, "", "error", source,
                           "VS Code release feed does not begin with a stable version.")
        return Finding(_CATEGORY, "VS Code extension host", constraint, releases[0], "ambient", source,
                       "The manifest declares a minimum supported host. The caller supplies an editor.")
    except (OSError, ValueError, KeyError, TypeError) as error:
        return Finding(_CATEGORY, "VS Code extension host", "", "", "error", source, str(error))


def _browser_engine(browser: Path | None) -> Finding:
    name = "Chromium smoke client"
    source = "docs/tooling/playground.md#scope-and-launch"
    if browser is None:
        return Finding("host", name, "unavailable in this environment", "", "ambient", source,
                       "The browser supplier or operating system manages this optional qualification tool.")
    if sys.platform == "win32":
        command = ["powershell.exe", "-NoProfile", "-NonInteractive", "-Command",
                   "(Get-Item -LiteralPath $env:HOLDFAST_AUDIT_BROWSER).VersionInfo.ProductVersion"]
        environment = {**os.environ, "HOLDFAST_AUDIT_BROWSER": str(browser)}
    else:
        command = [str(browser), "--version"]
        environment = None
    try:
        result = subprocess.run(command, env=environment, capture_output=True, text=True, check=True, timeout=15,
                                stdin=subprocess.DEVNULL, encoding="utf-8", errors="replace")
        version = _source_pin(result.stdout, r"(\d+\.\d+\.\d+\.\d+)")
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        return Finding("host", name, "", "", "error", source, str(error))
    return Finding("host", name, version, "", "ambient", source,
                   f"Observed {browser.name}. The browser supplier or operating system manages updates.")


def _octicon_path(archive_path: Path, repo_license: str) -> str:
    with tarfile.open(archive_path, "r:gz") as archive:
        license_text = site_monaco._read_member(archive, "package/LICENSE").decode("utf-8")
        svg = site_monaco._read_member(archive, "package/build/svg/mark-github-16.svg").decode("utf-8")
    if license_text.split() != repo_license.split():
        raise ValueError("Octicons changed the MIT notice reviewed for the standalone mark")
    return _source_pin(svg.strip(), r'^<svg xmlns="http://www\.w3\.org/2000/svg" width="16" '
                       r'height="16" viewBox="0 0 16 16"><path d="([A-Za-z0-9.,+\s-]+)"'
                       r'(?:\s*/>|\s*></path>)</svg>$')


def _upgrade_octicon(root: Path, row: Finding, release: _Release) -> None:
    if release.metadata.get("license") != "MIT":
        raise ValueError("Octicons changed the published package license")
    with tempfile.TemporaryDirectory(prefix="holdfast-octicon-") as temporary:
        archive = Path(temporary) / "octicons.tgz"
        release.archive(archive)
        path = _octicon_path(archive, (root / "LICENSES/MIT.txt").read_text(encoding="utf-8"))
    revision = str(release.metadata.get("gitHead", ""))
    if not re.fullmatch("[0-9a-f]{40}", revision):
        raise ValueError("Octicons release omits its source revision")
    svg_path = root / "docs/github.svg"
    svg = svg_path.read_text(encoding="utf-8")
    marker = f"Primer Octicons mark-github-16 (v{row.current})"
    previous = _source_pin(svg, r'<path d="([A-Za-z0-9.,+\s-]+)"\s*/>')
    new_svg = _literal_change(_literal_change(svg, marker, f"Primer Octicons mark-github-16 (v{row.latest})"),
                              previous, path)
    notice_path = root / "THIRD-PARTY.md"
    notice = notice_path.read_text(encoding="utf-8")
    new_notice = _literal_change(notice, f"Primer Octicons v{row.current}'", f"Primer Octicons v{row.latest}'")
    for member in ("icons/mark-github-16.svg", "LICENSE"):
        old = r"https://github\.com/primer/octicons/blob/[^/]+/" + re.escape(member)
        new_notice = _literal_change(new_notice, _source_pin(new_notice, f"({old})"),
                                     f"https://github.com/primer/octicons/blob/{revision}/{member}")
    svg_path.write_text(new_svg, encoding="utf-8", newline="\n")
    try:
        notice_path.write_text(new_notice, encoding="utf-8", newline="\n")
    except OSError:
        svg_path.write_text(svg, encoding="utf-8", newline="\n")
        raise


def _member(path: Path, member: str) -> bytes:
    with tarfile.open(path, "r:gz") as archive:
        return site_monaco._read_member(archive, member)


def _same_notice(old: Path, new: Path, member: str) -> None:
    if _member(old, member) != _member(new, member):
        raise ValueError(f"{new.name} changed {member}; review upstream terms before incorporating it")


def _sanitizer_prelude(path: Path) -> bytes:
    source = _member(path, "package/dist/purify.es.mjs")
    _license, _, body = source.partition(b"\n")
    prelude, marker, _implementation = body.partition(b"\nconst entries = Object.entries;")
    if not marker or b"export { purify_default as default };" not in body:
        raise ValueError(f"{path.name} changed the DOMPurify distribution format")
    return prelude


def _browser_smoke(root: Path, browser: Path) -> None:
    environment = os.environ.copy()
    if (uv := dependency_python.validation_uv(root)) is not None:
        environment["PATH"] = os.pathsep.join((str(uv.parent), environment.get("PATH", "")))
    result = subprocess.run(
        [sys.executable, "tools/run.py", "holdfast-site", "--smoke-browser", str(browser),
         "--browser-sha256", file_sha256(browser)],
        cwd=root, env=environment, capture_output=True, text=True, timeout=180, check=False)
    if result.returncode:
        raise ValueError(f"Chromium playground smoke failed: {(result.stderr or result.stdout).strip()[-1500:]}")


def _monaco_revision(version: str) -> str:
    refs = github_refs("microsoft/monaco-editor")
    name = f"refs/tags/v{version}"
    revision = refs.get(f"{name}^{{}}") or refs.get(name)
    if revision is None:
        raise ValueError("Monaco release tag does not resolve to an upstream commit")
    return revision


def _browser_notice(notice: str, old: dict[str, str], new: dict[str, str],
                    archive_sha: str, replace_dom: bool) -> str:
    begin, marker, remainder = notice.partition("## Browser playground assets\n")
    browser_notice, finish, after = remainder.partition('<a id="independent-trace-importer"></a>')
    if not marker or not finish:
        raise ValueError("third-party browser inventory moved")
    if old[_MONACO] != new[_MONACO]:
        old_revision = _source_pin(browser_notice, r"revision \x60([0-9a-f]{40})\x60\.")
        old_sha = _source_pin(browser_notice, r"SHA-256 \x60([0-9a-f]{64})\x60\.")
        browser_notice = browser_notice.replace(old_revision, _monaco_revision(new[_MONACO])).replace(old_sha, archive_sha)
    for name in (_MONACO, "esbuild", _SANITIZER, _DIFF, _BABEL):
        browser_notice = browser_notice.replace(old[name], new[name])
    replacement_note = (
        "Preparation replaces Monaco's embedded DOMPurify module with the exact release\n"
        "listed below. The dependency updater qualifies the resulting editor and worker in Chromium.\n"
    )
    if replace_dom and replacement_note not in browser_notice:
        browser_notice = _literal_change(
            browser_notice, "owns the byte pins.\n", "owns the byte pins.\n" + replacement_note)
    if not replace_dom:
        browser_notice = browser_notice.replace(replacement_note, "")
    return begin + marker + browser_notice + finish + after


def _bundle_sources(source: str, old: dict[str, str], new: dict[str, str], monaco_sha: str,
                    esbuild_hashes: dict[str, str], notice_hashes: dict[str, str], identity: str,
                    replace_dom: bool) -> str:
    for name, key in (("MONACO_VERSION", _MONACO), ("ESBUILD_VERSION", "esbuild"),
                      ("_DOMPURIFY_VERSION", _SANITIZER), ("_BABEL_VERSION", _BABEL), ("_DIFF_VERSION", _DIFF)):
        source = _literal_change(source, f'{name} = "{old[key]}"', f'{name} = "{new[key]}"')
    source = _literal_change(source, f'_MONACO_SHA256 = "{_version_pin(source, "_MONACO_SHA256")}"',
                             f'_MONACO_SHA256 = "{monaco_sha}"')
    source = _literal_change(source, f'_BUNDLE_SHA256 = "{_version_pin(source, "_BUNDLE_SHA256")}"',
                             f'_BUNDLE_SHA256 = "{identity}"')
    previous = _source_pin(source, r"(?m)^_DOMPURIFY_REPLACEMENT = (True|False)$")
    source = _literal_change(source, f"_DOMPURIFY_REPLACEMENT = {previous}",
                             f"_DOMPURIFY_REPLACEMENT = {replace_dom}")
    for package, digest in esbuild_hashes.items():
        current = _source_pin(source, rf'"{package}": "([0-9a-f]{{64}})"')
        source = _literal_change(source, f'"{package}": "{current}"', f'"{package}": "{digest}"')
    for name, digest in notice_hashes.items():
        previous = site_monaco._LICENSE_ARCHIVES[name][1]
        source = _literal_change(source, f'"{previous}"', f'"{digest}"')
    return source


def _upgrade_bundle(root: Path, source: str, old: dict[str, str],
                    candidates: dict[str, _Release], browser: Path) -> dict[str, str]:
    monaco = candidates[_MONACO]
    esbuild = candidates["esbuild"]
    sanitizer = candidates[_SANITIZER]
    if any(not _STABLE.fullmatch(release.version) for release in (monaco, esbuild, sanitizer)):
        raise ValueError("browser build candidates require stable releases")
    dependencies = _monaco_dependencies(monaco)
    if set(dependencies) != {"marked", _SANITIZER, _DIFF}:
        raise ValueError("Monaco dependency closure changed; review new runtime components and notices")
    replace_dom = sanitizer.version != dependencies[_SANITIZER]
    installed = {**dependencies, _MONACO: monaco.version, "esbuild": esbuild.version, _SANITIZER: sanitizer.version}
    installed[_CODICONS] = _codicons(monaco.version)
    installed[_BABEL] = _babel_version(sanitizer.version)
    installed.update({f"@esbuild/{target}": esbuild.version for target in site_monaco._ESBUILD_SHA256})
    changed = {name: version for name, version in installed.items() if version != old.get(name)}
    for item in _advisories(changed):
        if item.status in {"error", "security"}:
            raise ValueError(f"candidate browser security check for {item.name}: {item.detail}")
    package, executable = site_monaco._esbuild_platform()
    with tempfile.TemporaryDirectory(prefix="holdfast-browser-deps-") as temporary:
        work = Path(temporary)
        monaco_path = work / "monaco-editor.tgz"
        monaco_sha = monaco.archive(
            monaco_path, expected_sha256=_version_pin(source, "_MONACO_SHA256") if monaco.version == old[_MONACO] else "")
        if monaco.version != old[_MONACO]:
            previous = work / "monaco-editor-previous.tgz"
            _release(_MONACO, old[_MONACO]).archive(previous, expected_sha256=_version_pin(source, "_MONACO_SHA256"))
            for member in site_monaco._NOTICES.values():
                _same_notice(previous, monaco_path, member)
        archives = {name: work / f"{name}.tgz" for name in _NOTICES}
        notice_hashes = {}
        for notice, name in _NOTICES.items():
            before = work / f"{notice}.previous.tgz"
            old_sha = site_monaco._LICENSE_ARCHIVES[notice][1]
            _release(name, old[name]).archive(before, expected_sha256=old_sha)
            release = sanitizer if name == _SANITIZER else _release(name, installed[name])
            notice_hashes[notice] = release.archive(archives[notice])
            _same_notice(before, archives[notice], "package/LICENSE")
            if name == _SANITIZER and replace_dom and _sanitizer_prelude(before) != _sanitizer_prelude(archives[notice]):
                raise ValueError("DOMPurify distribution changed its Babel helper prelude")
        if esbuild.version != old["esbuild"]:
            previous = work / "esbuild-previous.tgz"
            next_esbuild = work / "esbuild-upstream.tgz"
            _release("esbuild", old["esbuild"]).archive(previous)
            esbuild.archive(next_esbuild)
            _same_notice(previous, next_esbuild, "package/LICENSE.md")
        esbuild_hashes = {}
        for target in site_monaco._ESBUILD_SHA256:
            previous_hash = _source_pin(source, rf'"{target}": "([0-9a-f]{{64}})"')
            if target == package or esbuild.version != old["esbuild"]:
                esbuild_hashes[target] = _release(f"@esbuild/{target}", esbuild.version).archive(
                    work / f"{target}.tgz", expected_sha256=previous_hash if esbuild.version == old["esbuild"] else "")
            else:
                esbuild_hashes[target] = previous_hash
        replacement = site_monaco._replacement(archives, replace_dom)
        notices = site_monaco._notice_archives(root, archives)
        build_path = work / "build"
        build_path.mkdir()
        files = site_monaco._build(build_path, monaco_path, work / f"{package}.tgz", executable, replacement)
        files.update(notices)
        if f"@license DOMPurify {sanitizer.version} ".encode() not in files["editor.js"]:
            raise ValueError("the published editor does not contain the candidate DOMPurify bytes")
        identity = site_monaco._bundle_identity(files)
        _publish_candidate(root, source, old, installed, monaco_sha, esbuild_hashes, notice_hashes,
                           files, identity, replacement is not None, browser)
    return installed


def _publish_candidate(root: Path, source: str, old: dict[str, str], new: dict[str, str],
                       archive_sha: str, esbuild_hashes: dict[str, str], notice_hashes: dict[str, str],
                       files: dict[str, bytes], identity: str, replace_dom: bool, browser: Path) -> None:
    source_path = root / _OWNED
    notice_path = root / "THIRD-PARTY.md"
    notice = notice_path.read_text(encoding="utf-8")
    new_source = _bundle_sources(source, old, new, archive_sha, esbuild_hashes, notice_hashes, identity, replace_dom)
    new_notice = _browser_notice(notice, old, new, archive_sha, replace_dom)
    target = root / "out/monaco" / f"monaco-{new[_MONACO]}.zip"
    target.parent.mkdir(parents=True, exist_ok=True)
    saved = target.read_bytes() if target.is_file() else None
    try:
        site_monaco._write_bundle(target, files)
        source_path.write_text(new_source, encoding="utf-8", newline="\n")
        notice_path.write_text(new_notice, encoding="utf-8", newline="\n")
        _browser_smoke(root, browser)
    except (OSError, ValueError, subprocess.SubprocessError):
        source_path.write_text(source, encoding="utf-8", newline="\n")
        notice_path.write_text(notice, encoding="utf-8", newline="\n")
        if saved is None:
            target.unlink(missing_ok=True)
        else:
            target.write_bytes(saved)
        raise


def _syntax_consumer(work: Path, release: _Release, notice: str, source: str,
                     previous: str) -> tuple[Path, str, str]:
    name = release.name
    url = f"{_REGISTRY}/{name}/-/{name}-{previous}.tgz"
    old_hash = _source_pin(notice, re.escape(url) + r"\)\n\(archive SHA-256 \x60([0-9a-f]{64})\x60")
    before, candidate = work / f"{name}-previous.tgz", work / f"{name}.tgz"
    _release(name, previous).archive(before, expected_sha256=old_hash)
    new_hash = release.archive(candidate)
    members = _SYNTAX[name]
    directory = work / name
    for member in ("package.json", *members):
        body = _member(candidate, f"package/{member}")
        binding = directory / member
        binding.parent.mkdir(parents=True, exist_ok=True)
        binding.write_bytes(body)
        if member == "package.json":
            package = json.loads(body)
            if package.get("name") != name or package.get("version") != release.version or package.get("dependencies"):
                raise ValueError(f"{name} changed package identity or runtime dependencies")
            continue
        old_body = _member(before, f"package/{member}")
        if member in {"LICENSE.md", "LICENSE.txt", "NOTICES.txt"} and body != old_body:
            raise ValueError(f"{name} changed a reviewed upstream license or notice")
        old_digest, new_digest = (sha256_bytes(data) for data in (old_body, body))
        source = _literal_change(source, f'"{old_digest}"', f'"{new_digest}"')
    if release.metadata.get("license") != "MIT":
        raise ValueError(f"{name} changed the reviewed package license")
    if release.version != previous:
        source = source.replace(f'"{previous}"', f'"{release.version}"')
        notice = _literal_change(notice, f"\x60{name}\x60 \x60{previous}\x60", f"\x60{name}\x60 \x60{release.version}\x60")
        notice = _literal_change(notice, url, url.replace(f"-{previous}.tgz", f"-{release.version}.tgz"))
        notice = _literal_change(notice, old_hash, new_hash)
    return directory, notice, source


def _syntax_tool(name: str, expected: str, inputs: tuple[Path, ...]) -> Path:
    candidates = [directory / name for directory in inputs]
    if (executable := shutil.which(name)) is not None:
        candidates.append(Path(executable))
    for candidate in candidates:
        if candidate.is_file() and file_sha256(candidate) == expected:
            return candidate.resolve()
    raise ValueError(f"Provision the pinned Linux ARM64 {name} executable in out/highlight-consumers or on PATH.")


def _upgrade_syntax(root: Path, old: dict[str, str], releases: dict[str, _Release],
                    inputs: tuple[Path, ...]) -> None:
    if sys.platform != "linux" or platform.machine().lower() not in {"arm64", "aarch64"}:
        raise ValueError("Syntax consumer upgrades need the Linux ARM64 qualification lane.")
    findings = _advisories({name: releases[name].version for name in _SYNTAX if name in releases})
    for item in findings:
        if item.status in {"error", "security"}:
            raise ValueError(f"candidate syntax security check for {item.name}: {item.detail}")
    source_path = root / "tools/toolchain/highlight_qualification.py"
    notice_path = root / "THIRD-PARTY.md"
    runner_path = root / "tools/editor/textmate/qualify.mjs"
    original = {path: path.read_text(encoding="utf-8") for path in (source_path, notice_path, runner_path)}
    source, notice, runner = (original[path] for path in (source_path, notice_path, runner_path))
    engine = _syntax_tool("tree-sitter", _version_pin(source, "TREE_SITTER_SHA256"), inputs)
    runtime = (root / "tools/toolchain/node_runtime.py").read_text(encoding="utf-8")
    node = _syntax_tool("node", _version_pin(runtime, "LINUX_ARM64_SHA256"), inputs)
    with tempfile.TemporaryDirectory(prefix="holdfast-syntax-deps-") as temporary:
        work = Path(temporary)
        consumers = {}
        for name in _SYNTAX:
            release = releases.get(name) or _release(name, old[name])
            if not _STABLE.fullmatch(release.version):
                raise ValueError(f"{name} upgrade requires a stable release")
            consumers[name], notice, source = _syntax_consumer(work, release, notice, source, old[name])
            if name == "vscode-textmate":
                runner = _literal_change(runner, f"version: '{old[name]}'", f"version: '{release.version}'")
        report = root / "out/dependency-syntax.json"
        report.parent.mkdir(parents=True, exist_ok=True)
        environment = os.environ.copy()
        if (uv := dependency_python.validation_uv(root)) is not None:
            environment["PATH"] = os.pathsep.join((str(uv.parent), environment.get("PATH", "")))
        try:
            for path, content in ((source_path, source), (notice_path, notice), (runner_path, runner)):
                path.write_text(content, encoding="utf-8", newline="\n")
            result = subprocess.run([
                sys.executable, "tools/run.py", "holdfast-highlight", "qualify", "--tree-sitter", str(engine), "--node", str(node),
                "--textmate-package", str(consumers["vscode-textmate"]),
                "--oniguruma-package", str(consumers["vscode-oniguruma"]), "--output", str(report),
            ], cwd=root, env=environment, capture_output=True, text=True, check=False, timeout=300, stdin=subprocess.DEVNULL)
            if result.returncode or json.loads(report.read_bytes()).get("accepted_syntax_assets") is not True:
                _syntax_failure(result)
        except (OSError, ValueError, subprocess.SubprocessError):
            for path, text in original.items():
                path.write_text(text, encoding="utf-8", newline="\n")
            raise


def _syntax_failure(result: subprocess.CompletedProcess[str]) -> None:
    raise ValueError(f"Native syntax qualification failed: {(result.stderr or result.stdout).strip()[-1500:]}")


def review(root: Path, *, apply: bool, browser: Path | None = None, inputs: tuple[Path, ...] = ()) -> list[Finding]:
    """Compare npm releases and apply coherent, qualified browser changes when requested."""
    try:
        source = (root / _OWNED).read_text(encoding="utf-8")
        current = _current_packages(root, source)
    except (OSError, ValueError) as error:
        return [Finding(_CATEGORY, "browser pin inventory", "", "", "error", _OWNED, str(error))]
    findings = []
    try:
        current = _monaco_dependencies(_release(_MONACO, current[_MONACO])) | current
    except ValueError as error:
        findings.append(Finding(_CATEGORY, "embedded Monaco inventory", current[_MONACO], "", "error",
                                _metadata_url(_MONACO, current[_MONACO]), str(error)))
    try:
        current[_CODICONS] = _codicons(current[_MONACO])
    except (OSError, ValueError) as error:
        findings.append(Finding(_CATEGORY, _CODICONS, "", "", "error",
                                "https://github.com/microsoft/monaco-editor", str(error)))
    current.update({f"@esbuild/{platform}": current["esbuild"] for platform in site_monaco._ESBUILD_SHA256})
    rows = {}
    releases = {}
    for name, version in current.items():
        rows[name], candidate = _version_review(name, version)
        if candidate is not None:
            releases[name] = candidate
    findings.extend((_extension_engine(root), _oniguruma(current["vscode-oniguruma"]), _browser_engine(browser)))
    if apply and rows[_OCTICONS].status == "outdated":
        try:
            _upgrade_octicon(root, rows[_OCTICONS], releases[_OCTICONS])
            rows[_OCTICONS] = replace(rows[_OCTICONS], status="applied", detail="Verified and refreshed the standalone SVG.")
            current[_OCTICONS] = rows[_OCTICONS].latest
        except (OSError, ValueError, KeyError, tarfile.TarError) as error:
            rows[_OCTICONS] = replace(rows[_OCTICONS], status="manual", detail=str(error))
    update = tuple(name for name in (_MONACO, "esbuild", _SANITIZER) if rows[name].status == "outdated")
    if apply and update and browser is None:
        for name in update:
            rows[name] = replace(rows[name], status="manual",
                                 detail="Chromium or Edge is required to qualify a new browser bundle.")
    if apply and update and browser is not None:
        targets = (_MONACO, "esbuild", _SANITIZER)
        try:
            selected = {name: (releases[name] if name in update else _release(name, current[name])) for name in targets}
            installed = _upgrade_bundle(root, source, current, selected, browser.resolve(strict=True))
            for name, version in installed.items():
                if name in rows and version != current[name]:
                    rows[name] = replace(rows[name], status="applied", latest=version,
                                         detail="Refreshed exact archive and bundle hashes and passed the Chromium smoke.")
            current.update(installed)
        except (OSError, ValueError, KeyError, tarfile.TarError, subprocess.SubprocessError) as error:
            for name in update:
                rows[name] = replace(rows[name], status="manual", detail=str(error))
    syntax = {name: releases[name] for name in _SYNTAX if rows[name].status == "outdated"}
    if apply and syntax:
        try:
            _upgrade_syntax(root, current, syntax, inputs)
            for name, release in syntax.items():
                rows[name] = replace(rows[name], status="applied", detail="Verified refreshed native syntax consumers.")
                current[name] = release.version
        except (OSError, ValueError, KeyError, tarfile.TarError, subprocess.SubprocessError) as error:
            for name in syntax:
                rows[name] = replace(rows[name], status="manual", detail=str(error))
    sanitizer = current[_SANITIZER]
    try:
        helper = _babel_version(sanitizer)
        if helper != current[_BABEL]:
            findings.append(Finding(_CATEGORY, _BABEL, current[_BABEL], helper, "error", _babel_lock(sanitizer),
                                    "The reviewed helper archive does not match the sanitizer's release lock."))
    except (OSError, ValueError) as error:
        findings.append(Finding(_CATEGORY, _BABEL, "", "", "error", _babel_lock(sanitizer), str(error)))
    return [*rows.values(), *findings, *_advisories(current)]
