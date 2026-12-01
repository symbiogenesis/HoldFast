# SPDX-License-Identifier: Apache-2.0
"""Prepare and verify the shared, same-origin Monaco editor bundle."""

import hashlib
import json
import platform
import subprocess
import sys
import tarfile
import tempfile
import urllib.request
import zipfile
import zlib
from pathlib import Path

from toolchain.atomic import atomic_path
from toolchain.hashing import file_sha256

# Upstream archive and license review: [Browser playground assets](../../THIRD-PARTY.md#browser-editor-assets).
MONACO_VERSION = "0.58.0"
ESBUILD_VERSION = "0.28.2"
ASSET_PREFIX = "monaco/"
_MONACO_SHA256 = "253af1cef64c21ada6743ab7b6786116fa00e30a0a42107f860e7a745d0ebfde"
_ESBUILD_SHA256 = {
    "linux-arm64": "a96dbfa41d3ef5dbd1ef22b1c10d5187be9267e86093a870f06402a7ec931596",
    "linux-x64": "9573bb2233aab0f9ea7647d5cca9726113cc1768de61d66b17267f4db84488f6",
    "win32-arm64": "b3cffeaa165134f7da679c8619266953afd5f41641a254615a57e757f67c7336",
    "win32-x64": "7286c3611b6f1f4c4d9ec90adcbc478407ff0d28ead96567f361d53e67613e19",
}
_BUNDLE_SHA256 = "093105c0b7ff4851b3d0cfc8862e484783af1950146632e60ad8c19eb23719d3"
_NOTICES = {"LICENSE.txt": "package/LICENSE", "ThirdPartyNotices.txt": "package/ThirdPartyNotices.txt"}
_REGISTRY = "https://registry.npmjs.org"
_DOMPURIFY_VERSION = "3.4.17"
_DOMPURIFY_REPLACEMENT = False
_DIFF_VERSION = "0.0.2-145"
_LICENSE_ARCHIVES = {
    "DOMPurify-LICENSE.txt": (
        f"{_REGISTRY}/dompurify/-/dompurify-{_DOMPURIFY_VERSION}.tgz",
        "056cbdae276897208b88c21d1d779adfa09ad7be488a2f510a28e900d3bbffe7",
    ),
    "VSCode-Diff-LICENSE.txt": (
        f"{_REGISTRY}/@vscode/diff/-/diff-{_DIFF_VERSION}.tgz",
        "a981687d484aa1b9503d4300d365ddd3c4e5a70b4cbf3097c4cd59484eb3ad67",
    ),
}
_BABEL_LICENSE_URL = ("https://raw.githubusercontent.com/babel/babel/"
                      "a0690e39ea63cdcc3d9282ece739e6677c83ad6e/packages/babel-helpers/LICENSE")
_BABEL_LICENSE_SHA256 = "4be9d87b56a306293223b490c0d0b245e9e94f39884147bf051a6c7b825aeb30"
_EDITOR_ENTRY = "package/esm/vs/editor/editor.main.js"
_EDITOR_CONTRIBUTIONS = "import './contrib/anchorSelect/browser/anchorSelect.js';"
_DOMPURIFY_ENTRY = "package/esm/vs/base/browser/dompurify/dompurify.js"
_ARCHIVE_LIMIT = 64 * 1024 * 1024
_BUNDLE_LIMIT = 16 * 1024 * 1024
_SUFFIXES = {".css", ".js", ".svg", ".ttf", ".txt", ".wasm"}


def _bundle_path(root: Path) -> Path:
    return root / "out" / "monaco" / f"monaco-{MONACO_VERSION}.zip"


def _bundle_identity(files: dict[str, bytes]) -> str:
    manifest = {name: hashlib.sha256(body).hexdigest() for name, body in files.items()}
    return hashlib.sha256(json.dumps(manifest, sort_keys=True, separators=(",", ":")).encode("ascii")).hexdigest()


def _read_bundle(path: Path) -> dict[str, bytes]:
    if not path.is_file() or path.stat().st_size > _BUNDLE_LIMIT:
        raise ValueError("Monaco bundle is absent or exceeds its archive limit")
    try:
        with zipfile.ZipFile(path) as archive:
            entries = archive.infolist()
            names = {entry.filename for entry in entries}
            if (len(entries) != len(names) or sum(entry.file_size for entry in entries) > _BUNDLE_LIMIT
                    or any(Path(name).name != name or Path(name).suffix not in _SUFFIXES for name in names)):
                raise ValueError("invalid Monaco bundle inventory")
            files = {entry.filename: archive.read(entry) for entry in entries}
    except (zipfile.BadZipFile, RuntimeError, EOFError, zlib.error) as error:
        raise ValueError("invalid Monaco bundle archive") from error
    if _bundle_identity(files) != _BUNDLE_SHA256:
        raise ValueError("Monaco bundle differs from the reviewed output")
    return files


def assets(root: Path, *, required: bool = False) -> dict[str, bytes]:
    """Read the complete verified asset snapshot, or leave the editor in plain-text mode."""
    try:
        files = _read_bundle(_bundle_path(root))
    except (OSError, ValueError) as error:
        if required:
            raise ValueError("verified Monaco bundle unavailable. Run holdfast-site --prepare-monaco.") from error
        return {}
    return {ASSET_PREFIX + name: body for name, body in files.items()}


def _download(url: str, destination: Path, expected: str) -> None:
    with (urllib.request.urlopen(url, timeout=30) as response,  # noqa: S310 - Fixed HTTPS URLs and checked bytes.
          destination.open("wb") as output):
        output.write(response.read(_ARCHIVE_LIMIT + 1))
    if destination.stat().st_size > _ARCHIVE_LIMIT or file_sha256(destination) != expected:
        raise ValueError(f"unexpected archive bytes for {url}")


def _read_member(archive: tarfile.TarFile, member: str) -> bytes:
    entry = archive.getmember(member)
    if not entry.isfile() or entry.size > _BUNDLE_LIMIT or (stream := archive.extractfile(entry)) is None:
        raise ValueError(f"missing regular archive member {member}")
    with stream:
        return stream.read()


def _notice_archives(root: Path, work: Path, archives: dict[str, Path]) -> dict[str, bytes]:
    babel = work / "babel-LICENSE.txt"
    _download(_BABEL_LICENSE_URL, babel, _BABEL_LICENSE_SHA256)
    notices = {babel.name: babel.read_bytes()}
    for name, archive_path in archives.items():
        with tarfile.open(archive_path, "r:gz") as archive:
            notices[name] = _read_member(archive, "package/LICENSE")
    attribution = ("VS Code Codicons by Microsoft and contributors, distributed with Monaco Editor.\n"
                   "https://github.com/microsoft/vscode-codicons\n"
                   "The font bytes are unchanged. Licensed under CC BY 4.0.\n\n")
    license_text = (root / "LICENSES" / "CC-BY-4.0.txt").read_text(encoding="utf-8")
    notices["Codicons-LICENSE.txt"] = (attribution + license_text).encode("utf-8")
    return notices


def _build(directory: Path, monaco: Path, esbuild: Path, executable_name: str,
           replacement: Path | None = None) -> dict[str, bytes]:
    with tarfile.open(monaco, "r:gz") as archive:
        archive.extractall(directory, members=(entry for entry in archive if entry.name.startswith("package/esm/")
                                               and (entry.isfile() or entry.isdir())),
                           filter="data")
        notices = {name: _read_member(archive, member) for name, member in _NOTICES.items()}
    if replacement is not None:
        target = directory / _DOMPURIFY_ENTRY
        if not target.is_file() or target.is_symlink():
            raise ValueError("Monaco DOMPurify module moved or changed type")
        with tarfile.open(replacement, "r:gz") as archive:
            body = _read_member(archive, "package/dist/purify.es.mjs")
        target.write_bytes(body.split(b"\n//# sourceMappingURL=", maxsplit=1)[0])
    entry = directory / _EDITOR_ENTRY
    _, anchor, contributions = entry.read_text(encoding="utf-8").partition(_EDITOR_CONTRIBUTIONS)
    if not anchor:
        raise ValueError("Monaco standalone contribution entry point changed")
    # Keep the contributions used by the [HoldFast browser editor](../../docs/tooling/playground.md#browser-behavior).
    entry.write_text("// HoldFast bundle of Monaco standalone editor contributions.\n" + anchor + contributions,
                     encoding="utf-8", newline="\n")
    executable = directory / Path(executable_name).name
    with tarfile.open(esbuild, "r:gz") as archive:
        executable.write_bytes(_read_member(archive, executable_name))
    executable.chmod(0o755)
    command = [str(executable), f"editor=./{_EDITOR_ENTRY}",
               "worker=./package/esm/vs/editor/common/services/editorWebWorkerMain.js",
               "--bundle", "--format=esm", "--minify", "--target=es2022",
               "--loader:.ttf=file", "--loader:.wasm=file", "--loader:.svg=file",
               "--outdir=bundle", "--log-level=warning"]
    subprocess.run(command, cwd=directory, check=True, timeout=120, stdin=subprocess.DEVNULL)
    return {**notices, **{path.name: path.read_bytes() for path in (directory / "bundle").iterdir()}}


def _esbuild_platform() -> tuple[str, str]:
    architecture = {"amd64": "x64", "x86_64": "x64", "arm64": "arm64", "aarch64": "arm64"}
    package = f"{sys.platform}-{architecture.get(platform.machine().lower(), '')}"
    if package not in _ESBUILD_SHA256:
        raise ValueError("Monaco preparation requires a Linux or Windows x64 or ARM64 host")
    executable = "package/esbuild.exe" if sys.platform == "win32" else "package/bin/esbuild"
    return package, executable


def _write_bundle(path: Path, files: dict[str, bytes]) -> None:
    with zipfile.ZipFile(path, "w", zipfile.ZIP_DEFLATED) as archive:
        for name, body in sorted(files.items()):
            archive.writestr(name, body)


def _replacement(archives: dict[str, Path], enabled: bool) -> Path | None:
    return archives["DOMPurify-LICENSE.txt"] if enabled else None


def prepare(root: Path) -> Path:
    """Download the exact inputs, build in isolation and atomically publish the reviewed bundle."""
    target = _bundle_path(root)
    if assets(root):
        return target
    package, executable = _esbuild_platform()
    target.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="prepare-", dir=target.parent) as temporary:
        work = Path(temporary)
        monaco = work / "monaco.tgz"
        esbuild = work / "esbuild.tgz"
        _download(f"{_REGISTRY}/monaco-editor/-/monaco-editor-{MONACO_VERSION}.tgz", monaco, _MONACO_SHA256)
        _download(f"{_REGISTRY}/@esbuild/{package}/-/{package}-{ESBUILD_VERSION}.tgz", esbuild, _ESBUILD_SHA256[package])
        archives = {name: work / f"{name}.tgz" for name in _LICENSE_ARCHIVES}
        for name, (url, expected) in _LICENSE_ARCHIVES.items():
            _download(url, archives[name], expected)
        replacement = _replacement(archives, _DOMPURIFY_REPLACEMENT)
        files = _build(work, monaco, esbuild, executable, replacement)
        files.update(_notice_archives(root, work, archives))
        with atomic_path(target) as pending:
            _write_bundle(pending, files)
            _read_bundle(pending)
    return target
