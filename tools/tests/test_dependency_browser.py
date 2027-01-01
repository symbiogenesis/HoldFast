# SPDX-License-Identifier: Apache-2.0
"""Verified npm archives and the browser build share the exact replacement path."""

import base64
import hashlib
import io
import json
import subprocess
import tarfile
import tempfile
from pathlib import Path
from threading import Barrier
from unittest.mock import patch

from tests.harness import Case, ensure, raises
from toolchain import dependency_browser, site_monaco

INDEPENDENT_CASES = True


def _archive(path: Path, entries: dict[str, bytes]) -> None:
    with tarfile.open(path, "w:gz") as archive:
        for name, body in entries.items():
            member = tarfile.TarInfo(name)
            member.size = len(body)
            archive.addfile(member, io.BytesIO(body))


def _checked_archive() -> None:
    body = b"npm package archive"
    digest = hashlib.sha256(body).hexdigest()
    integrity = "sha512-" + base64.b64encode(hashlib.sha512(body).digest()).decode("ascii")
    url = "https://registry.npmjs.org/dompurify/-/dompurify-3.5.0.tgz"
    release = dependency_browser._Release("dompurify", "3.5.0", {"dist": {"tarball": url, "integrity": integrity}})
    with tempfile.TemporaryDirectory() as temporary:
        target = Path(temporary) / "archive.tgz"
        with patch.object(dependency_browser, "get_bytes", return_value=body) as get:
            ensure(release.archive(target, expected_sha256=digest) == digest and target.read_bytes() == body,
                   "archive was not written with its verified SHA-256")
            get.assert_called_once_with(url, limit=site_monaco._ARCHIVE_LIMIT)
            with raises(ValueError):
                release.archive(target, expected_sha256="1" * 64)
        with patch.object(dependency_browser, "get_bytes", return_value=b"tampered"), raises(ValueError):
            release.archive(target)
        ensure(target.read_bytes() == body, "failed verification replaced the existing archive")


def _octicon_upgrade() -> None:
    source = Path(__file__).resolve().parents[2]
    latest = "999.0.0"
    revision = "a" * 40
    package = dependency_browser._OCTICONS
    with tempfile.TemporaryDirectory() as temporary:
        root = Path(temporary)
        for name in ("docs/github.svg", "LICENSES/MIT.txt", "THIRD-PARTY.md"):
            target = root / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes((source / name).read_bytes())
        icon = root / "docs/github.svg"
        before = icon.read_text(encoding="utf-8")
        version = dependency_browser._source_pin(before, r"Primer Octicons mark-github-16 \(v([\d.]+)\)")
        notice = root / "THIRD-PARTY.md"
        before_notice = notice.read_text(encoding="utf-8")
        archive = root / "octicons.tgz"
        path = "M1 1L2 2"
        member = ('<svg xmlns="http://www.w3.org/2000/svg" width="16" height="16" viewBox="0 0 16 16">'
                  f'<path d="{path}"/></svg>').encode()
        license_text = (root / "LICENSES/MIT.txt").read_bytes()
        _archive(archive, {"package/LICENSE": license_text, "package/build/svg/mark-github-16.svg": member})
        body = archive.read_bytes()
        url = f"https://registry.npmjs.org/{package}/-/octicons-{latest}.tgz"
        integrity = "sha512-" + base64.b64encode(hashlib.sha512(body).digest()).decode("ascii")
        release = dependency_browser._Release(package, latest, {
            "license": "MIT", "gitHead": revision, "dist": {"tarball": url, "integrity": integrity},
        })
        row = dependency_browser.Finding("browser/npm", package, version, latest, "outdated", url)
        with patch.object(dependency_browser, "get_bytes", return_value=body):
            dependency_browser._upgrade_octicon(root, row, release)
        previous = dependency_browser._source_pin(before, r'<path d="([^"]+)"\s*/>')
        ensure(icon.read_text(encoding="utf-8") == before.replace(f"v{version}", f"v{latest}").replace(previous, path),
               "the Octicons upgrade changed the notice or surrounding SVG markup")
        new_notice = notice.read_text(encoding="utf-8")
        ensure(f"Primer Octicons v{latest}" in new_notice
               and f"/{revision}/icons/mark-github-16.svg" in new_notice and f"/{revision}/LICENSE" in new_notice
               and new_notice != before_notice, "the Octicons upgrade left stale revision documentation")


def _sanitizer_prelude() -> None:
    prefix = b"/*! license */\nfunction helper() {}\nconst entries = Object.entries"
    export = b"\nexport { purify_default as default };"
    with tempfile.TemporaryDirectory() as temporary:
        archive = Path(temporary) / "dompurify.tgz"
        for tail in (b";", b", objectKeys = Object.keys;"):
            _archive(archive, {"package/dist/purify.es.mjs": prefix + tail + export})
            ensure(dependency_browser._sanitizer_prelude(archive) == b"function helper() {}",
                   "a declaration separator changed the reviewed Babel helper bytes")
        for source in (prefix + b"Extra;" + export, prefix + b";"):
            _archive(archive, {"package/dist/purify.es.mjs": source})
            with raises(ValueError):
                dependency_browser._sanitizer_prelude(archive)


def _browser_sanitizer() -> None:
    renderer = b"authoritative editor sanitizer"
    source_map = b"\n//# sourceMappingURL=ignored.map"
    with tempfile.TemporaryDirectory() as temporary:
        root = Path(temporary)
        monaco, esbuild, replacement = (root / name for name in ("monaco.tgz", "esbuild.tgz", "dompurify.tgz"))
        _archive(monaco, {
            site_monaco._EDITOR_ENTRY: site_monaco._EDITOR_CONTRIBUTIONS.encode(),
            site_monaco._DOMPURIFY_ENTRY: b"embedded old sanitizer",
            **dict.fromkeys(site_monaco._NOTICES.values(), b"reviewed notice"),
        })
        _archive(esbuild, {"package/bin/esbuild": b"test build tool"})
        _archive(replacement, {"package/dist/purify.es.mjs": renderer + source_map})

        def build(command: list[str], *, cwd: Path, **_options: object) -> subprocess.CompletedProcess[bytes]:
            (cwd / "bundle").mkdir()
            (cwd / "bundle/editor.js").write_bytes((cwd / site_monaco._DOMPURIFY_ENTRY).read_bytes())
            return subprocess.CompletedProcess(command, 0)

        work = root / "bundle-work"
        work.mkdir()
        with patch.object(site_monaco.subprocess, "run", side_effect=build):
            files = site_monaco._build(work, monaco, esbuild, "package/bin/esbuild", replacement)
        ensure(files["editor.js"] == renderer and files["LICENSE.txt"] == b"reviewed notice",
               "candidate replaced a notice or propagated the obsolete editor sanitizer")


def _rejected_bundle_input() -> None:
    started = Barrier(2 + len(site_monaco._LICENSE_ARCHIVES), timeout=10)

    def download(_url: str, path: Path, _expected: str) -> None:
        started.wait()
        if path.name == "DOMPurify-LICENSE.txt.tgz":
            raise ValueError("wrong sanitizer archive")
        path.write_bytes(b"fixture")

    with (tempfile.TemporaryDirectory() as temporary,
          patch.object(site_monaco, "_download", download),
          patch.object(site_monaco, "_build") as build):
        root = Path(temporary)
        with raises(ValueError) as rejected:
            site_monaco.prepare(root)
        ensure(str(rejected.exception) == "wrong sanitizer archive", "lost a parallel download failure")
        build.assert_not_called()
        ensure(not site_monaco._bundle_path(root).exists(), "published with a failed input")


def _verified_esbuild_cache() -> None:
    package = "win32-arm64"
    body = b"pinned build tool archive"
    digest = hashlib.sha256(body).hexdigest()
    with tempfile.TemporaryDirectory() as temporary, patch.dict(site_monaco._ESBUILD_SHA256, {package: digest}):
        root = Path(temporary)
        with patch.object(site_monaco.urllib.request, "urlopen", return_value=io.BytesIO(body)) as download:
            archive = site_monaco._esbuild_archive(root, root, package)
            ensure(archive.read_bytes() == body, "the pinned esbuild download did not reach the build")
            archive.unlink()
            site_monaco._esbuild_archive(root, root, package)
            ensure(archive.read_bytes() == body and download.call_count == 1,
                   "a second build must reuse the verified archive")
        cached = root / "out" / "monaco" / archive.name
        cached.write_bytes(b"invalid cache")
        with patch.object(site_monaco.urllib.request, "urlopen", return_value=io.BytesIO(b"wrong download")), \
                raises(ValueError):
            site_monaco._esbuild_archive(root, root, package)
        ensure(cached.read_bytes() == b"invalid cache", "a failed download was published in the cache")


def _maintainer_advisory_fills_database_gap() -> None:
    advisory = "GHSA-hrxw-jjj6-2g2j"
    published = [{
        "ghsa_id": advisory,
        "html_url": f"https://github.com/cure53/DOMPurify/security/advisories/{advisory}",
        "vulnerabilities": [{
            "package": {"name": "dompurify", "ecosystem": "npm"},
            "vulnerable_version_range": "< 3.5.0",
            "patched_versions": "3.5.0",
        }],
    }]
    with patch.object(dependency_browser, "get_bytes", return_value=json.dumps(published).encode()), \
            patch.object(dependency_browser, "osv", return_value={}):
        affected = dependency_browser._advisories({"dompurify": "3.4.17"})
        clean = dependency_browser._advisories({"dompurify": "3.5.0"})
    ensure(any(item.status == "security" and advisory in item.source for item in affected),
           "the first-party advisory was lost when the wider feed had no findings")
    ensure(all(item.status != "security" for item in clean), "the patched version was reported as affected")


def _rendered_advisory_fallback() -> None:
    repository = "maintainer/fixture"
    guid = "GHSA-1234-5678-9abc"
    index = f"https://github.com/{repository}/security/advisories"
    detail = f"{index}/{guid}"
    pages = {
        index: f'<a href="/{repository}/security/advisories/{guid}">Published advisory</a>'.encode(),
        detail: (b'<h2>Package</h2><span class="f4 color-fg-default text-bold">fixture</span>'
                 b'<h2>Affected versions</h2><div>&lt; 2.0.0</div>'
                 b'<h2>Patched versions</h2><div>2.0.0</div>'),
    }

    def fetch(url: str) -> bytes:
        if url.startswith("https://api.github.com/"):
            raise ValueError("anonymous REST quota exhausted")
        return pages[url]

    with patch.object(dependency_browser, "get_bytes", side_effect=fetch):
        records = dependency_browser._published_advisories(repository)
    ensure(records == ((guid, detail, "fixture", "< 2.0.0", "2.0.0"),),
           "the rate-limited audit failed to use official rendered advisory ranges")


def _cold_browser_smoke() -> None:
    root, browser = Path("candidate"), Path("edge")
    with patch.object(dependency_browser, "file_sha256", return_value="a" * 64), \
            patch.object(dependency_browser.dependency_python, "validation_uv", return_value=None), \
            patch.object(dependency_browser.subprocess, "run", return_value=subprocess.CompletedProcess([], 0)) as run:
        dependency_browser._browser_smoke(root, browser)
    ensure(run.call_args.args[0][1:] == ["tools/run.py", "holdfast-site", "--smoke-browser", str(browser),
                                        "--browser-sha256", "a" * 64] and run.call_args.kwargs["cwd"] == root,
           "browser smoke did not bootstrap the candidate's locked tool environment")


def _bundled_babel_version() -> None:
    package = "node_modules/@babel/helpers"
    helper = {"version": "7.29.15", "integrity": "sha512-reviewed"}
    lock = {"name": "dompurify", "version": "3.5.0", "packages": {package: helper}}
    release = dependency_browser._Release("@babel/helpers", "7.29.15", {"dist": {"integrity": helper["integrity"]}})
    with (patch.object(dependency_browser, "get_json", return_value=lock),
          patch.object(dependency_browser, "_release", return_value=release)):
        ensure(dependency_browser._babel_version("3.5.0") == "7.29.15",
               "bundled Babel helper did not use the selected DOMPurify release lock")
        with raises(ValueError):
            dependency_browser._babel_version("3.4.17")
        helper["integrity"] = "sha512-different"
        with raises(ValueError, msg="accepted a different helper archive with the same version"):
            dependency_browser._babel_version("3.5.0")
    lock["packages"] = {package: {"version": "^7.29.15"}}
    with patch.object(dependency_browser, "get_json", return_value=lock), raises(ValueError):
        dependency_browser._babel_version("3.5.0")


def _ambient_browser_version() -> None:
    browser = Path("browser.exe")
    result = subprocess.CompletedProcess([], 0, "150.0.8100.1\n", "")
    with patch.object(dependency_browser.sys, "platform", "win32"), \
            patch.object(dependency_browser.subprocess, "run", return_value=result) as run:
        finding = dependency_browser._browser_engine(browser)
    ensure(finding.current == "150.0.8100.1" and finding.status == "ambient"
           and run.call_args.args[0][0] == "powershell.exe"
           and run.call_args.kwargs["env"]["HOLDFAST_AUDIT_BROWSER"] == str(browser),
           "the browser audit did not read the selected Windows executable's installed version")


def _pinned_syntax_tool() -> None:
    with tempfile.TemporaryDirectory() as temporary:
        root = Path(temporary)
        cached, path_tool = root / "node", root / "different-node"
        cached.write_bytes(b"pinned tool")
        path_tool.write_bytes(b"different tool")
        expected = hashlib.sha256(cached.read_bytes()).hexdigest()
        with patch.object(dependency_browser.shutil, "which", return_value=str(path_tool)):
            ensure(dependency_browser._syntax_tool("node", expected, (root,)) == cached.resolve(),
                   "syntax upgrade ignored the pinned executable supplied by the originating worktree")
            with raises(ValueError):
                dependency_browser._syntax_tool("node", expected, ())


def cases() -> list[Case]:
    return [
        Case("npm archives require registry SRI and preserve recorded bytes", _checked_archive),
        Case("Octicons upgrades preserve the standalone SVG notice", _octicon_upgrade),
        Case("the Babel prelude ends at separate or grouped DOMPurify declarations", _sanitizer_prelude),
        Case("the verified browser build swaps the embedded sanitizer", _browser_sanitizer),
        Case("Pages and Monaco share only verified esbuild archives", _verified_esbuild_cache),
        Case("a failed parallel download stops the editor build", _rejected_bundle_input),
        Case("the npm audit independently checks maintainer advisories", _maintainer_advisory_fills_database_gap),
        Case("the npm audit falls back to rendered maintainer advisories", _rendered_advisory_fallback),
        Case("the browser smoke bootstraps the candidate's locked environment", _cold_browser_smoke),
        Case("the audit reads the bundled Babel helper version from DOMPurify's lock", _bundled_babel_version),
        Case("the audit observes the browser version without opening an editor window", _ambient_browser_version),
        Case("syntax upgrades prefer the provisioned executable with the pinned bytes", _pinned_syntax_tool),
    ]
